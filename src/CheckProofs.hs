{-# LANGUAGE RecordWildCards, FlexibleContexts, LambdaCase, TypeApplications #-}

{-|
Module      : CheckProofs
Description : Checking equational reasoning
License     : MIT

Untrusted tactic layer of the checker: decodes tactics from the
desugared program, selects rewrite sites, proposes one-step proofs
("Kernel.Pf") to the trusted kernel ("Kernel") and chains the
kernel-verified transitions into whole theorems. The output theorems
are kernel objects: this layer cannot construct one itself.
-}
module CheckProofs
  ( checkProofs
  , checkProofsReport
  , checkProofsTheorems
  ) where

import GHC
    ( runGhc,
      setSessionDynFlags,
      getSessionDynFlags,
      GhcMonad(..), guessTarget, setTargets, depanal, mgModSummaries, parseModule, typecheckModule, desugarModule, DesugaredModule (dm_core_module), LoadHowMuch (LoadAllTargets), load)
import GHC.Paths (libdir)
import GHC.Driver.Backend (interpreterBackend)
import GHC.Driver.Main (hscCompileCoreExpr)
import GHC.Runtime.Interpreter (wormhole)
import GHC.Settings.Config (cProjectVersion)
import GHC.Core
import GHC.Core.Map.Type (deBruijnize)
import GHC.Core.Predicate ( isDictId )
import GHC.Core.Class ( Class, classMethods, classSCSelIds, classTyCon, classTyVars )
import GHC.Plugins hiding (L, getModule)
import Control.Monad.IO.Class (MonadIO)

import System.FilePath ((</>), takeExtension, takeDirectory, takeFileName)
import System.Environment (lookupEnv)
import System.Directory
    ( XdgDirectory (..)
    , doesDirectoryExist
    , getHomeDirectory
    , getXdgDirectory
    , listDirectory
    )

import Control.Monad.State.Lazy ( StateT, runStateT, gets, modify )
import Control.Monad.Except ( ExceptT, runExceptT, MonadError(..) )
import Control.Exception (SomeException)
import Control.Monad (filterM, guard, unless)
import Data.Maybe (mapMaybe, maybeToList, listToMaybe, fromMaybe, isJust, isNothing)
import Data.Generics.Uniplate.Data (universe)
import Data.Functor ((<&>))
import Data.List (find, isPrefixOf, nubBy, unsnoc, partition, elemIndex)
import Data.Bifunctor (first)
import Data.Function (on)
import Unsafe.Coerce (unsafeCoerce)

import Kernel
    ( Theorem, thmLeft, thmRight
    , alphaEq, postThm, prettyExpr
    , KernelST(..), KernelM
    , getStrById, inlineLets, FuncDef
    , kernelBeta, kernelEvidence
    , caseSplitLeaves, substVars
    , Ctx(..), plugCtx, mapCtxExprs, congrThm
    , Pf(..), kernelStep
    , InductionPlan, Hyp, hypLhs, ipVar, ipBranchIhs, ipOthers
    , CaseProposal(..), IndCase, icCase, icBranchIhs, caseHyp
    , indPlan, indThm, pushHyps, popHyps
    , LawDef, lawId, lawClass, dictClassArgs, defaultMethodOf
    , lawGoal, lawOwnBinds, dischargeLaw, undischargedLaws
    )
import qualified Kernel (transThm, madePostulate, casesThm, symThm, madeLaw)
import AstInfo
import Log ( LogNode(..), renderLog )
import PrettyString (prettyString, prettyStringReport, prettyType)
import Tactic (Tactic)
import SortDecls ( sorteDeclConvrs )


proofbasePath :: FilePath
proofbasePath = "src" </> "ProofBase.hs"

checkProofs :: String -> IO ()
checkProofs filePath = putStr =<< checkProofsReport filePath

-- | Run the checker on the file and return everything 'checkProofs' prints to stdout
checkProofsReport :: String -> IO String
checkProofsReport filePath = fst <$> checkProofsResult filePath

-- | Run the checker and return, for every successfully proved
-- declaration, the kernel-built theorem of its whole chain.
checkProofsTheorems :: String -> IO [(Id, Theorem)]
checkProofsTheorems filePath = snd <$> checkProofsResult filePath

checkProofsResult :: String -> IO (String, [(Id, Theorem)])
checkProofsResult filePath = do
  runGhc (Just libdir) $ do
    dflags' <- getSessionDynFlags
    -- Interpreted GHCi-like session: the proof module is compiled to
    -- bytecode, so its top-level values (user tactics) can be loaded
    -- and run by the checker. The user tactics import the API module
    -- "Tactic" from this very build of the checker library, so the
    -- session must also see the cabal inplace package db.
    pkgDb <- liftIO findInplacePkgDb
    storeDbs <- liftIO findCabalStoreDbs
    -- Optional package db with a @ghc-internal@ (and friends) rebuilt
    -- with @-fexpose-all-unfoldings@. It is searched first, so it
    -- shadows the matching global units.
    unfoldDb <- liftIO (lookupEnv "CHECKPROOFS_PKG_DB")
    -- Keep rewrite rules on under the interpreter backend: by default it
    -- drops optimization flags (see its "unoptimized-core-for-interpreter"
    -- warning), and then postulate rules never fire. Interface pragmas
    -- (unfoldings) must be read: external definitions are unfolded from
    -- them by the kernel.
    let dflags = (gopt_unset
                    (gopt_unset (gopt_set dflags' Opt_EnableRewriteRules)
                       Opt_UnoptimizedCoreForInterpreter)
                    Opt_IgnoreInterfacePragmas)
          { backend = interpreterBackend
          , ghcLink = LinkInMemory
          -- the finder resolves the checked file's imports against the
          -- target directories; explicit targets (the file itself and
          -- ProofBase) do not need this
          , importPaths = takeDirectory filePath : importPaths dflags'
          , packageDBFlags =
              [PackageDB (PkgDbPath db) | db <- maybeToList unfoldDb
                                             ++ maybeToList pkgDb ++ storeDbs]
                ++ packageDBFlags dflags'
          , packageFlags = maybe [] (const [exposeCheckProofs]) pkgDb
                             ++ packageFlags dflags'
          }
    _ <- setSessionDynFlags dflags

    let analyzing_file_str = "ANALYZING FILE: " ++ filePath ++ "\n"
    (mg_main, mg_deps, mg_base) <- getModulesGuts filePath
    -- The session record captured now (after the load) carries the
    -- home package table of the linked modules; the tactic loader
    -- compiles expressions against it.
    session <- getSession

    let astState = getState session (mg_binds mg_main) (map mg_binds mg_deps) (mg_binds mg_base)
    astState' <- liftIO $ resolveTactics astState
    (report, theorems) <- liftIO $ analyzeModuleSt astState'

    return (analyzing_file_str ++ "\n" ++ report, theorems)


-- | @-package checkProofs@ for the checker session.
exposeCheckProofs :: PackageFlag
exposeCheckProofs =
  ExposePackage "-package checkProofs" (PackageArg "checkProofs") (ModRenaming True [])

-- | The cabal inplace package db registering this build of the
-- checker library, @dist-newstyle\/packagedb\/ghc-\<version\>@. User
-- tactics link against the library's shared build from it. Nothing
-- when the checker runs outside a cabal build tree.
findInplacePkgDb :: IO (Maybe FilePath)
findInplacePkgDb = do
  let dbDir = "dist-newstyle" </> "packagedb" </> ("ghc-" ++ cProjectVersion)
  exists <- doesDirectoryExist dbDir
  if not exists
    then return Nothing
    else do
      confs <- listDirectory dbDir
      return (if any ((== ".conf") . takeExtension) confs then Just dbDir else Nothing)


-- | Cabal store package dbs for this GHC version. The inplace
-- registration depends on store units (mtl, uniplate, ...), so the
-- session cannot expose the checker library without them. The store
-- directory name carries a compiler id suffix, hence the prefix scan.
findCabalStoreDbs :: IO [FilePath]
findCabalStoreDbs = do
  state_store <- getXdgDirectory XdgState ("cabal" </> "store")
  home <- getHomeDirectory
  fmap concat $ mapM fromStoreRoot [state_store, home </> ".cabal" </> "store"]
  where
    fromStoreRoot root = do
      exists <- doesDirectoryExist root
      if not exists
        then return []
        else do
          subs <- listDirectory root
          let matching =
                [ root </> sub </> "package.db"
                | sub <- subs
                , ("ghc-" ++ cProjectVersion) `isPrefixOf` sub ]
          filterM hasConfs matching
    hasConfs db = do
      exists <- doesDirectoryExist db
      if not exists
        then return False
        else any ((== ".conf") . takeExtension) <$> listDirectory db



-- | Get Module guts for provided file, all its home-module imports
-- and ProofsBase.hs. The checked file's module is @main@; the other
-- home modules (transitive imports besides 'ProofBase') are checked
-- alongside it, so their proved lemmas register as postulates for the
-- main module's @T.prop@.
getModulesGuts :: GhcMonad m => String -> m (ModGuts, [ModGuts], ModGuts)
getModulesGuts filePath =
  do
    targets <- mapM (\fp -> guessTarget fp Nothing Nothing) [filePath, proofbasePath]
    setTargets targets
    _ <- load LoadAllTargets

    modGraph <- depanal [] False
    let (base_summs, rest) = partition isBase $ mgModSummaries modGraph
    mg_base <-
      case base_summs of
        [ms] -> getModGuts ms
        _    -> error $ "Error. Expected single `ProofBase` module. All modules:\n" ++ showSDocUnsafe (ppr (map (moduleName . ms_mod) (mgModSummaries modGraph)))
    let (main_summs, dep_summs) = partition isMainFile rest
    mg_main <-
      case main_summs of
        [ms] -> getModGuts ms
        _    -> error $ "Error. Expected to find single module for " ++ filePath ++ ". All modules:\n" ++ showSDocUnsafe (ppr (map (moduleName . ms_mod) rest))
    mg_deps <- mapM getModGuts dep_summs
    return (mg_main, mg_deps, mg_base)
  where
    getModGuts :: GhcMonad m => ModSummary -> m ModGuts
    getModGuts ms = parseModule ms >>= typecheckModule >>= desugarModule <&> dm_core_module
    isBase = ("ProofBase" ==) . moduleNameString . moduleName . ms_mod
    isMainFile ms = maybe False ((== takeFileName filePath) . takeFileName) (ml_hs_file (ms_location ms))


---- COLLECTING AST STATE
-- | Tactic-layer state: the embedded kernel state plus the decoded
-- conversions and report bookkeeping.
data CheckerST = CheckerST {
  st_kernel       :: KernelST,

  -- | Conversions grouped by declaration.
  st_declconvrs   :: [DeclConversions],

  -- | Number of generated conversions.
  st_cnvrs_count  :: Int,

  -- | Identifier of the declaration currently being processed.
  st_declconvr_id :: Maybe Id,

  -- | Tactics of the proof module, keyed by the pretty print of their
  -- annotation expression. Left is a load error, reported when the
  -- tactic is applied. Filled by 'resolveTactics'.
  st_tactics      :: [(String, Either String Tactic)],

  -- | The default methods stating a law of their class, among the
  -- declarations of 'st_declconvrs'.
  st_lawdecls     :: [Id],

  -- | The report entry of every law, by its default method.
  st_lawreports   :: [(Id, DeclReport)],

  -- | The proofs of laws for instances: the binding carrying the proof
  -- chain, the dictionary of the instance and the law.
  st_lawimpls     :: [(Id, Id, LawDef)],

  -- | The instance laws a proof chain was looked for for: the
  -- dictionary of the instance and the method of the law. An open law
  -- beyond these has no chain that would report it.
  st_lawtried     :: [(Id, Id)]
}

-- | Checker monad.
type CheckerM = ExceptT String (StateT CheckerST IO)

-- | Run a kernel computation on the embedded kernel state, splicing
-- the log entries it emitted into the tree in order. Open scope
-- frames ('withScopeC') survive: only the top forest is reset.
zoomKernel :: KernelM a -> CheckerM a
zoomKernel kma =
  do
    ks <- gets st_kernel
    let saved_log = ks_log ks
    (res, ks') <- liftIO $ runStateT (runExceptT kma) ks { ks_log = [] }
    modify (\st -> st { st_kernel = ks' { ks_log = saved_log ++ ks_log ks' } })
    either throwError return res

-- | Checker-level scope of the log (which lives in the kernel state):
-- brackets the action with a push/pop of one frame. Push and pop edit
-- the kernel state directly — through 'zoomKernel' the splice would
-- resurrect the pre-push forest in front of the emptied one. On an
-- error the scope closes with a @!!@ marker before the error is
-- rethrown, so the death site stays visible.
withScopeC :: String -> CheckerM a -> CheckerM a
withScopeC hdr act =
  do
    modify $ \st -> let ks = st_kernel st in st { st_kernel =
      ks { ks_frames = (hdr, ks_log ks) : ks_frames ks, ks_log = [] } }
    r <- act `catchError` \e -> popC [LogLine ("!! " ++ firstLine e)] >> throwError e
    popC []
    return r
  where
    popC extra = modify $ \st -> let ks = st_kernel st in case ks_frames ks of
      (h, outer) : frames -> st { st_kernel =
        ks { ks_frames = frames, ks_log = LogScope h (extra ++ ks_log ks) : outer } }
      [] -> error "Internal error. Log scope underflow."
    firstLine = unwords . take 1 . lines

-- | Run a case branch with the induction hypotheses it owns. The
-- frame is popped even when the branch fails, so a failed branch
-- cannot leak hypotheses into the following ones.
withHypsC :: [Hyp] -> CheckerM a -> CheckerM a
withHypsC hyps act =
  do
    zoomKernel (pushHyps hyps)
    r <- act `catchError` \e -> zoomKernel popHyps >> throwError e
    zoomKernel popHyps
    return r

indPlanK :: CaseProposal -> [CaseProposal] -> CheckerM (Maybe InductionPlan)
indPlanK main others = zoomKernel $ Kernel.indPlan main others

indThmK :: InductionPlan -> [Theorem] -> [[Theorem]] -> CheckerM Theorem
indThmK plan brs others = zoomKernel $ Kernel.indThm plan brs others

transThm :: Theorem -> Theorem -> CheckerM Theorem
transThm tl tr = zoomKernel $ Kernel.transThm tl tr

madePostulate :: Id -> Theorem -> CheckerM ()
madePostulate fn_id thm = zoomKernel $ Kernel.madePostulate fn_id thm

casesThm :: [(Var, CoreExpr)] -> CoreExpr -> CoreExpr -> CoreExpr
         -> [Theorem] -> CheckerM Theorem
casesThm js ce lhs rhs brs = zoomKernel $ Kernel.casesThm js ce lhs rhs brs

-- | Get Checker state. The chains of the checked module and of its
-- home-module imports share one definition pool and one dependency
-- order (see "SortDecls").
getState :: HscEnv -> CoreProgram -> [CoreProgram] -> CoreProgram -> CheckerST
getState hscEnv core_binds dep_binds base_binds = CheckerST {
  st_kernel = KernelST {
    st_funcdefs  = binds,
    st_base_defs = flattenBinds base_binds,
    st_postldefs = [],
    st_hscenv    = hscEnv,
    ks_log       = [],
    ks_frames    = [],
    st_hyps      = [],
    st_laws      = [],
    st_lawinsts  = []
  },
  st_declconvrs   = sortedDeclConvrs,
  st_cnvrs_count  = 0,
  st_declconvr_id = Nothing,
  st_tactics      = [],
  st_lawdecls     = lawDecls,
  st_lawreports   = [],
  st_lawimpls     = [],
  st_lawtried     = []
  -- TODO. maybe add st_counter = CheckerCounter{}
}
  where
  binds    = map (fmap inlineLets) $ flattenBinds (concat dep_binds ++ core_binds)
  -- a default method carrying a chain states a law of its class
  lawDecls = [ f_id | (f_id, body) <- binds
              , isJust (defaultMethodOf f_id (fst (collectBinders body))) ]
  sortedDeclConvrs = case sorteDeclConvrs $ concatMap collectConvrs binds of
    Left cyrcles -> error $ "Error. Cyrcle dependencies were found.\n" ++ showSDocUnsafe (ppr cyrcles)
    Right sdc    -> sdc

-- | Compile every distinct tactic annotation of the proof module:
-- each is a closed expression of type 'Tactic.Tactic' (the module
-- typechecks only because '(--.)' demands it), already desugared in
-- this session. The annotation's Core is compiled directly
-- ('GHC.Driver.Main.hscCompileCoreExpr'): no parsing or extra
-- typechecking happens, the bytecode linker resolves the free Ids
-- (the module's top-level values, the standard tactic library) from
-- the loaded module, so the single 'unsafeCoerce' below is the only
-- trust step.
resolveTactics :: CheckerST -> IO CheckerST
resolveTactics st = do
  loaded <- mapM loadTactic anns
  return st { st_tactics = loaded }
  where
  hscEnv = st_hscenv (st_kernel st)
  interp = hscInterp hscEnv
  -- unique annotations keyed by their pretty print; the structural
  -- markers (T.qed is filtered out during collection, T.postulate is
  -- recognized at analysis time) are never compiled
  anns = nubBy ((==) `on` fst)
    [ (prettyString ann, ann)
    | (_, cnvrs) <- st_declconvrs st, cnvr <- concatMap convrSteps cnvrs
    , Just ann <- [cn_ann cnvr]
    , not (isPostulateAnn ann) ]

  loadTactic :: (String, CoreExpr) -> IO (String, Either String Tactic)
  loadTactic (key, ann) =
    let compiled = do
          (fhv, _linkables, _pkgs) <-
            hscCompileCoreExpr hscEnv noSrcSpan (globaliseFrees ann)
          unsafeCoerce <$> wormhole interp fhv
    in do
      r <- try @SomeException compiled
      return (key, either (Left . loadErr ann . show) Right r)

  -- | Top-level binders of a desugared (pre-simplification) 'ModGuts'
  -- are local Ids, but an expression handed to 'hscCompileCoreExpr'
  -- must have global free Ids only: the simplifier inside refines
  -- free locals against its in-scope set and panics otherwise.
  -- Globalising keeps the 'Name', so the bytecode linker still
  -- resolves the Id to the already-loaded top-level closure.
  globaliseFrees :: CoreExpr -> CoreExpr
  globaliseFrees expr = substExpr subst expr
    where
    subst = mkOpenSubst (mkInScopeSet (exprFreeVars expr))
      [ (v, Var (globaliseId v)) | v <- exprFreeIdsList expr, isLocalId v ]

  loadErr ann e = "Failed to load tactic " ++ prettyString ann ++ ".\n" ++ e

-- | One element of a proof chain: a line (with its tactic
-- annotation, if any) or a bare case line recognized as a case split:
-- its case expression, the position it occupies in the lines around
-- it and its per-leaf branch chains.
data Elem
  = ELine CoreExpr (Maybe CoreExpr)
  | ECase CoreExpr Ctx [[Conversion]]

-- | The line an element stands for.
elemLine :: Elem -> CoreExpr
elemLine (ELine l _)      = l
elemLine (ECase ce ctx _) = plugCtx ctx ce

-- | Helper function for collecting conversions from function defenition
collectConvrs :: FuncDef -> [DeclConversions]
collectConvrs (f_id, f_body) = case convs of
    []      -> []
    _       -> [(f_id, convs)]
  where
  -- The chains: every maximal @===@ spine is one chain (a decl
  -- defined by pattern matching has one per clause, in source order),
  -- read left to right; a line wrapped in @--.@ carries its tactic
  -- annotation, a bare line gets 'Nothing'.  Unannotated lines are
  -- real chain members here, not silently skipped gaps. A bare case
  -- line is a case split: it connects the lines on both sides, with
  -- one branch chain per live leaf of its split tree.
  chain_roots
    = [ e | e <- eqq_apps, not (or [ isSubtermOf e p | p <- eqq_apps ]) ]
  eqq_apps = [ e | e <- universe f_body, isEqqApp e ]
  isSubtermOf e p = any (eqStructure e) (drop 1 (universe p))
  eqStructure a b = deBruijnize a == deBruijnize b
  isEqqApp e = case collectArgs e of
    (Var v, _) -> getStrById v == "==="
    _          -> False
  convs
    | null chain_roots = annotatedConvs
    | otherwise        = concatMap (chainConvs js_top) chain_roots

  -- join points the case compilation may jump into: the leading
  -- non-recursive let-bindings of the declaration body
  js_top = fst (stripLets f_body)

  -- a case line is read against the line before it, which tells where
  -- the case sits; the first line of a chain has none
  chainConvs js = go . chainElems js Nothing
    where
    go (ELine l ann : rest)
      | maybe False isQedAnn ann = go rest
      | otherwise = case rest of
          ELine l' _       : _     -> mkConv l l' ann Nothing : go rest
          ECase ce ctx brs : rest' -> splitConv l ce ctx brs rest' : go rest'
          []                       -> []
    -- a chain never starts with a case line
    go (ECase {} : _) = []
    go [] = []
    -- the case line connects the lines on both sides of it through the
    -- position it occupies in them; without a goal line after it, or
    -- with one that differs from the line before at another position
    -- too, it is an ordinary line
    splitConv l ce ctx brs rest = case rest of
      ELine l' _ : _ | Just sp <- mkSplit ctx ce brs l l' -> mkSplitConv l l' sp
      _ -> mkConv l (elemLine (ECase ce ctx brs)) Nothing Nothing
    mkSplit ctx ce brs l l' = do
      lhs <- plugee ctx l
      rhs <- plugee ctx l'
      return Split { sp_case = ce, sp_ctx = ctx, sp_lhs = lhs
                   , sp_rhs = rhs, sp_branches = brs }
    mkSplitConv l l' sp = Conversion
      { cn_lhs = l, cn_rhs = l', cn_ann = Nothing, cn_split = Just sp }
  mkConv lhs rhs ann mb_split = Conversion
    { cn_lhs = lhs, cn_rhs = rhs, cn_ann = ann, cn_split = mb_split }

  -- the line before a line tells where a case sits in it; the first
  -- line of a chain has none
  chainElems js prev e
    | isEqqApp e = case collectArgs e of
        (Var _, _ : left : right : _) -> case chainElems js prev left of
          []   -> []
          els  -> els ++ [lineElem js (bareLine (last els)) right]
        _ -> []
    | otherwise = [lineElem js prev e]
  -- a case line follows a bare line only: a line carrying a tactic
  -- annotation proves its own step, to an ordinary line
  bareLine (ELine l Nothing) = Just l
  bareLine _                = Nothing
  -- a bare case line with a recognized split shape and a non-empty
  -- chain in every branch is a case-split element; any other line is
  -- a normal chain member (an annotated case line fails honestly as
  -- a normal conversion)
  lineElem js prev e = case toLine e of
    (e', Nothing) | Just (ce, ctx, brs) <- splitBrs js prev e' -> ECase ce ctx brs
    (e', ann) -> ELine e' ann
  -- the line at the case position: the lines around it must differ
  -- there only (join points the line introduces go with the split)
  splitBrs js prev e = do
    let (js', e') = stripLets e
    before <- prev
    (ctx, ce) <- caseInLine before e'
    brs <- caseBranches (js ++ js') ce
    guard (all (not . null) brs)
    return (ce, ctx, brs)

  -- branch chains of a split line: the live leaves of its tree, each
  -- leaf read as a chain of its own (so a case line inside a branch is
  -- a split again) and substituted along its path commitments; the
  -- kernel service 'casesThm' computes the expected endpoints with the
  -- very same substitution
  caseBranches js ce = case caseSplitLeaves js ce of
    Right leaves -> Just [ branchChain sub (chainConvs js body) | (sub, body) <- leaves ]
    Left _       -> Nothing
  branchChain sub = map (inConv (substVars sub))
  inConv f c = c { cn_lhs = f (cn_lhs c), cn_rhs = f (cn_rhs c)
                 , cn_split = fmap (inSplit f) (cn_split c) }
  inSplit f sp = sp { sp_case = f (sp_case sp), sp_ctx = mapCtxExprs f (sp_ctx sp)
                    , sp_lhs = f (sp_lhs sp), sp_rhs = f (sp_rhs sp)
                    , sp_branches = map (map (inConv f)) (sp_branches sp) }
  toLine e = case collectArgs e of
    (Var v, _ : ln : ann : _)
      | getStrById v == "--." -> (fst (stripTrailingAnn ln), Just ann)
    _ -> stripTrailingAnn e
  -- @--.@ is infixl 9 and @===@ is infixl 0, so on the final line of a
  -- chain a trailing @line --. T@ wraps not the line but the last
  -- argument of the line's application spine (@A === x *&* (cs --. T)@).
  -- The annotation belongs to the whole line: rebuild it without the
  -- wrapper and keep the annotation.
  stripTrailingAnn e = case collectArgs e of
    (Var f, args) | getStrById f /= "--.", Just (args', last_arg) <- unsnoc args ->
      case collectArgs last_arg of
        (Var w, _ : inner : ann : _)
          | getStrById w == "--."
          -> (dropTrailingAnn (foldl App (Var f) (args' ++ [inner])), Just ann)
        _ -> (e, Nothing)
    _ -> (e, Nothing)
  dropTrailingAnn = fst . stripTrailingAnn
  -- no @===@ spine: a statement-style chain of annotated lines only
  annotated_only =
    [ (argExpr, Just argComm)
    | (App (App (App (Var exprName) _) argExpr) argComm) <- universe f_body
    , "--." <- [getStrById exprName] ]
  annotatedConvs = go annotated_only
    where
    go ((l, ann) : rest@((l', _) : _))
      | maybe False isQedAnn ann = go rest
      | otherwise = mkConv l l' ann Nothing : go rest
    go _ = []
---- END COLLECTING AST STATE


---- UTILS
-- | Leading non-recursive let-bindings of an expression: join points
-- of the case compilation ('caseSplitLeaves' jumps into them).
stripLets :: CoreExpr -> ([(Id, CoreExpr)], CoreExpr)
stripLets (Let (NonRec j rhs) body) = (js ++ [(j, rhs)], tree)
  where (js, tree) = stripLets body
stripLets e = ([], e)

-- | Where a case line sits in the line before it: the one position
-- where the two differ, if the line before agrees with it everywhere
-- else (the whole line included).
caseInLine :: CoreExpr -> CoreExpr -> Maybe (Ctx, CoreExpr)
caseInLine = go
  where
    -- the frames found on the way down wrap the position found below
    go a b
      | alphaEq a b = Nothing
      | otherwise = case b of
          Case {} -> Just (Hole, b)
          App f x
            | App g y <- a, alphaEq y x -> first (\ctx -> CAppF ctx x) <$> go g f
            | App g y <- a, alphaEq g f -> first (CAppA g) <$> go y x
          _ -> Nothing

-- | The expression a line has at the position of a context, if it
-- agrees with the context everywhere else.
plugee :: Ctx -> CoreExpr -> Maybe CoreExpr
plugee Hole e = Just e
plugee (CAppF ctx arg) (App f x) | alphaEq x arg = plugee ctx f
plugee (CAppA g ctx) (App f x) | alphaEq f g = plugee ctx x
plugee _ _ = Nothing

-- | Arguments of a definition: the leading value-lambda binders of
-- its body; type-lambda and dictionary binders are skipped.
declArgs :: [FuncDef] -> Id -> [Id]
declArgs funcdefs decl_id =
  case find ((== decl_id) . fst) funcdefs of
    Just (_, body) -> leadingLams body
    Nothing        -> []
  where
    leadingLams (Lam b e)
      | isTyVar b || isDictId b = leadingLams e
      | otherwise               = b : leadingLams e
    leadingLams _ = []

-- | Is the annotation exactly the marker value from the \"Tactic\"
-- module (e.g. @T.qed@)? Markers are structural: the checker
-- recognizes the value itself instead of running it.
isTacticMarker :: String -> CoreExpr -> Bool
isTacticMarker occ expr = case expr of
  Var v -> occNameString (getOccName v) == occ
        && maybe False ((== "Tactic") . moduleNameString . moduleName)
             (nameModule_maybe (idName v))
  _     -> False

isQedAnn, isPostulateAnn :: CoreExpr -> Bool
isQedAnn      = isTacticMarker "qed"
isPostulateAnn = isTacticMarker "postulate"

-- | Compact human name of a tactic annotation: the constructor
-- applications of the @Tactic@ module, e.g. @reversed (prop)@. The
-- quoted names are shown by the tactic scopes inside the conversion.
ppAnn :: Maybe CoreExpr -> String
ppAnn Nothing  = "beta"
ppAnn (Just e) = ppTactic e

ppTactic :: CoreExpr -> String
ppTactic e = case collectArgs e of
  (Var f, args) -> occNameString (getOccName f) ++ concatMap sub args
  _             -> "?"
  where
    sub (Type _) = ""
    sub a | (Var g, _) <- collectArgs a, isTacticId g = " (" ++ ppTactic a ++ ")"
    sub _         = ""
    isTacticId g = maybe False ((== "Tactic") . moduleNameString . moduleName)
                     (nameModule_maybe (idName g))


mapPassStM :: (Monad m) => (a -> s -> m (b, s)) -> [a] -> s -> m [(b, s)]
mapPassStM _ [] _ = return []
mapPassStM f (a:as) s = do
  r@(_, s1) <- f a s
  (r :) <$> mapPassStM f as s1


incCnvrsCounter :: CheckerM ()
incCnvrsCounter = modify (\st -> st { st_cnvrs_count = st_cnvrs_count st + 1 })

newDeclCnvrs :: Id -> CheckerM ()
newDeclCnvrs decl_id = modify (\st -> st { st_cnvrs_count = 0, st_declconvr_id = Just decl_id })


------ Analyze
-- | Main analyzing entry function. Returns the report printed by
-- 'checkProofs' and the kernel-built theorem of every proved decl.
--
-- The laws of the classes come first ('registerLaws'): nothing proves
-- them there, but every proof that follows may use them. The other
-- declarations are then checked in dependency order, a method proving a
-- law for an instance together with the law it is to establish
-- ('analyzeDeclCnvrs'); the instances that still leave a law open are
-- reported last ('lawGaps').
analyzeModuleSt :: CheckerST -> IO (String, [(Id, Theorem)])
analyzeModuleSt checkerST =

  do
    (_, st1) <- runIn registerLaws checkerST
    let proofs = [ dc | dc@(d, _) <- st_declconvrs st1, d `notElem` st_lawdecls st1 ]
    result <- mapPassStM runChecker proofs st1
    let stN     = if null result then st1 else snd (last result)
        entries = [ (decl_id, res, st) | ((decl_id, res, st), _) <- result ]
    (gaps, _)   <- runIn lawGaps stN
    (report, _) <- runIn (mapM (entryOf entries) (st_declconvrs st1)) stN
    return ( prettyStringReport (report ++ gaps)
           , [ (rid, thm) | (_, Right (rid, thms), _) <- entries, thm <- thms ] )

  where
    runChecker :: DeclConversions -> CheckerST
               -> IO ((Id, Either String (Id, [Theorem]), CheckerST), CheckerST)
    runChecker dc@(decl_id, _) s =
      do
        (res, st1) <- runStateT (runExceptT (analyzeDeclCnvrs dc)) s
        -- a failed declaration leaves no proved rule or discharged law
        -- behind; its log is kept for the report
        let keepLog ks = ks { st_postldefs = st_postldefs (st_kernel s)
                            , st_lawinsts = st_lawinsts (st_kernel s) }
            st2 = case res of
              Right _ -> st1
              Left _  -> st1 { st_kernel = keepLog (st_kernel st1) }
        return ((decl_id, res, st2), st2)

    -- one entry per checked declaration, in the order they were
    -- checked: the law's own entry, or the proof's
    entryOf :: [(Id, Either String (Id, [Theorem]), CheckerST)]
            -> DeclConversions -> CheckerM DeclReport
    entryOf entries dc@(decl_id, _) = do
      lawdecls <- gets st_lawdecls
      if decl_id `elem` lawdecls
        then do
          reports <- gets st_lawreports
          return $ fromMaybe (error "Internal error. Law without a report entry.") (lookup decl_id reports)
        else case [ (res, st) | (d, res, st) <- entries, d == decl_id ] of
          [(res, st)] -> toEntry dc res st
          _           -> error "Internal error. Declaration without a result."

    -- a method proving a law for an instance is reported as that law
    -- for the instance: the title names the law and the instance, the
    -- forms are what the law asks for there
    toEntry (decl_id, cnvrs) res st = do
      impls     <- gets st_lawimpls
      funcdefs  <- gets (st_funcdefs . st_kernel)
      let proofs = [ (dfun, law) | (impl, dfun, law) <- impls, impl == decl_id ]
      goals     <- sequence [ goalForm law dfun | (dfun, law) <- proofs ]
      return DeclReport
        { dr_name  = decl_id,
          dr_args  = declArgs funcdefs decl_id,
          dr_forms = case (res, goals) of
            (Right _, [Just g]) -> [g]
            _                   -> either (const endpoints) (map thmForm . snd) res,
          dr_owner = listToMaybe
            [ lawLabel law ++ " [" ++ instanceHead dfun ++ "] :: " ++ prettyType (idType decl_id)
            | (dfun, law) <- proofs ],
          dr_law   = False,
          dr_error = either (Just . withLog) (const Nothing) res
        }
      where
        -- the declaration's log subtree is reported only on failure:
        -- the whole trail with dumps and the !! death markers
        withLog e = case ks_log (st_kernel st) of
          (node:_) -> e ++ "\n" ++ renderLog [node]
          []       -> e
        thmForm thm = (thmLeft thm, thmRight thm)
        -- a failed chain has no theorems: show the endpoints it
        -- attempted, from the first conversion to the last
        endpoints = case (cnvrs, unsnoc cnvrs) of
          (c : _, Just (_, last_conv)) -> [(cn_lhs c, cn_rhs last_conv)]
          _                             -> []

    analyzeDeclCnvrs :: DeclConversions -> CheckerM (Id, [Theorem])
    analyzeDeclCnvrs (decl_id, cnvrs) =
      withScopeC ("decl " ++ prettyString decl_id ++
                  " (" ++ show (length cnvrs) ++ " conversions)") $
        do
          newDeclCnvrs decl_id
          proofs <- lawProofsOf decl_id
          -- the chains are this law's attempt at the instance, whatever
          -- they establish: a failure below reports it, once, here
          mapM_ (\(dfun, law) -> modify (\st ->
                   st { st_lawtried = (dfun, lawId law) : st_lawtried st })) proofs
          transitions <- mapM analyzeConversion cnvrs
          thms        <- chainThms transitions
          if null proofs
            then do
              mapM_ (madePostulate decl_id) thms
              return (decl_id, thms)
            else do
              -- the proved law (one theorem over the whole definition)
              -- is the rule at the instance, not its separate clauses
              proved <- mapM (proveLaw decl_id thms) proofs
              mapM_ (madePostulate decl_id) proved
              return (decl_id, proved)

    -- The chains of a method proving a law for an instance must add up
    -- to the law for that instance.
    proveLaw decl_id thms (dfun, law) =
      withScopeC ("law " ++ prettyString (lawId law) ++ " for " ++ instanceHead dfun) $
        do
          funcdefs <- gets (st_funcdefs . st_kernel)
          body     <- maybe (throwError "Internal error. No body for the proof of a law.") return
                         (lookup decl_id funcdefs)
          thm      <- instanceLawThm law dfun body thms
          zoomKernel (dischargeLaw law dfun decl_id thm)
          return thm

    -- A decl defined by pattern matching desugars to several
    -- disconnected chains (one per equation clause); fold each into
    -- its own theorem. transThm rejects mismatches, so only genuinely
    -- connected transitions compose.
    chainThms []     = throwError "Internal error. Decl with no conversions."
    chainThms (t:ts) = go t ts
      where
        go acc []     = return [acc]
        go acc (u:us)
          | alphaEq (thmRight acc) (thmLeft u) = transThm acc u >>= \acc' -> go acc' us
          | otherwise                           = (acc :) <$> go u us

---- LAWS OF TYPE CLASSES
-- A law of a class is stated by the default definition of one of its
-- methods: the chain of the default says what every instance has to
-- prove. Nothing proves it there; what makes it hold is that every
-- instance of the class defines that method with a chain of its own,
-- from the law's left-hand side to its right-hand side.

-- | Run a checker action on a state: its result and the final state.
runIn :: CheckerM a -> CheckerST -> IO (a, CheckerST)
runIn act st =
  do
    (r, st') <- runStateT (runExceptT act) st
    either (error . ("Internal error. " ++)) (\a -> return (a, st')) r

-- | The action's result, or its error: for attempts whose failure is
-- reported, not propagated.
outcome :: CheckerM a -> CheckerM (Either String a)
outcome act = (Right <$> act) `catchError` (return . Left)

-- | Read the laws of the program's classes and find the proofs of their
-- instances, before any declaration is checked: a law must be at hand
-- to every proof that follows, whichever declaration states it.
registerLaws :: CheckerM ()
registerLaws = do
    decls <- gets st_declconvrs
    laws  <- gets st_lawdecls
    mapM_ registerLaw [ dc | dc@(d, _) <- decls, d `elem` laws ]
    impls <- lawImplementations
    modify (\st -> st { st_lawimpls = impls })
  where
    registerLaw (decl_id, cnvrs) = do
      funcdefs <- gets (st_funcdefs . st_kernel)
      let body   = fromMaybe (error "Internal error. Law without a body.") (lookup decl_id funcdefs)
          method = fromMaybe (error "Internal error. Law that is not a default method.")
                             (defaultMethodOf decl_id (fst (collectBinders body)))
          (lhs, rhs) = case (cnvrs, unsnoc cnvrs) of
            (c : _, Just (_, last_conv)) -> (cn_lhs c, cn_rhs last_conv)
            _ -> error "Internal error. Law without conversions."
      res <- outcome $ withScopeC ("law " ++ prettyString method ++
                                   " (" ++ show (length cnvrs) ++ " conversions)") $
        do
          newDeclCnvrs decl_id
          case cnvrs of
            [cnv] | isNothing (cn_split cnv) ->
              zoomKernel (Kernel.madeLaw decl_id (postThm lhs rhs))
            _ -> throwError "A law is stated as one equation, without case splits."
      -- the failed attempt's log: the scope just closed is the top node
      trail <- case res of
        Right _ -> return ""
        Left _  -> do
          nodes <- gets (ks_log . st_kernel)
          return $ case nodes of
            (node:_) -> "\n" ++ renderLog [node]
            []       -> ""
      modify (\st -> st { st_lawreports =
        (decl_id, DeclReport
          { dr_name  = method
          , dr_args  = declArgs funcdefs decl_id
          , dr_forms = [(lhs, rhs)]
          , dr_owner = Nothing
          , dr_law   = True
          , dr_error = either (\e -> Just (e ++ trail)) (const Nothing) res })
          : st_lawreports st })

-- | The proofs of laws for instances: for every instance dictionary of
-- a class with laws, the binding the dictionary holds for the method the
-- law is stated by. A field that is no named binding has no chain to
-- check; 'lawGaps' reports it.
lawImplementations :: CheckerM [(Id, Id, LawDef)]
lawImplementations = do
    funcdefs <- gets (st_funcdefs . st_kernel)
    laws     <- gets (st_laws . st_kernel)
    return [ (impl, dfun, law)
           | (dfun, body) <- funcdefs, isDFunId dfun
           , Just (cls, _) <- [dictClassArgs (dropForAlls (idType dfun))]
           , law <- laws, lawClass law == cls
           , Just k <- [elemIndex (lawId law) (classMethods cls)]
           , Just fields <- [dictMethodFields cls (snd (collectBinders body))]
           , Just impl <- [fieldFunction (fields !! k)] ]

-- | What the definition of an instance dictionary holds for the methods
-- of its class, in the class's order: the fields of the dictionary
-- constructor after the superclasses, or the method itself when the
-- dictionary is one (a class with a single method and no superclass,
-- whose instances are their method).
dictMethodFields :: Class -> CoreExpr -> Maybe [CoreExpr]
dictMethodFields cls inner =
  case collectArgs (castFree inner) of
    (Var f, args)
      | Just dc <- isDataConId_maybe f, dataConTyCon dc == classTyCon cls ->
          let fields = drop (length (classTyVars cls)) args
              n_sc   = length (classSCSelIds cls)
          in if length fields == n_sc + length (classMethods cls)
               then Just (drop n_sc fields)
               else Nothing
    _ | null (classSCSelIds cls), [_] <- classMethods cls -> Just [inner]
      | otherwise -> Nothing

castFree :: CoreExpr -> CoreExpr
castFree (Cast e _) = castFree e
castFree e = e

-- | The binding a dictionary field is defined by, if it is one: casts
-- are transparent, and so are a let and the applications the field may
-- still carry — the method applied to its type variables, to the
-- dictionaries of the instance's context.
fieldFunction :: CoreExpr -> Maybe Id
fieldFunction (Cast x _)             = fieldFunction x
fieldFunction (Let (NonRec b rhs) x) = fieldFunction (substVars [(b, rhs)] x)
fieldFunction (App (Lam b body) arg) = fieldFunction (substVars [(b, arg)] body)
fieldFunction (App f _)              = fieldFunction f
fieldFunction (Var v)                = Just v
fieldFunction _                      = Nothing

-- | The instance laws a declaration is the proof of.
lawProofsOf :: Id -> CheckerM [(Id, LawDef)]
lawProofsOf decl_id = do
    impls <- gets st_lawimpls
    return [ (dfun, law) | (impl, dfun, law) <- impls, impl == decl_id ]

-- | The theorem of a law for an instance from the proof chains of the
-- method stating it: one chain, or one per clause of a proof by pattern
-- matching, each under its pattern; they must run from the law's
-- left-hand side to its right-hand side. The law is stated with the
-- class operations of the instance's dictionary, the proof's lines name
-- the components the instance was built from, so each end of a chain is
-- brought to the law's by the resolution of the evidence
-- ('Kernel.kernelEvidence').
instanceLawThm :: LawDef -> Id -> CoreExpr -> [Theorem] -> CheckerM Theorem
instanceLawThm law dfun body thms =
  do
    let (binders, inner) = collectBinders body
        (js, tree)       = stripLets inner
    (goalL, goalR, extra) <- zoomKernel (lawGoal law dfun binders)
    case (tree, thms) of
      (Case (Var v) _ _ _, _)
        | v `elem` binders, null extra ->
            do
              leaves <- either throwError return (caseSplitLeaves js tree)
              unless (not (null thms) && length leaves == length thms) $
                throwError $
                  "The method is defined by " ++ show (length leaves) ++ " clauses, " ++
                  show (length thms) ++ " of which carry a proof chain."
              brs <- sequence
                [ bridged (substVars sub goalL) (substVars sub goalR) thm
                | ((sub, _), thm) <- zip leaves thms ]
              casesThm js tree goalL goalR brs
      (_, [thm]) ->
        do
          -- a proof stated as an equation of functions is applied to
          -- the law's arguments it leaves out
          let thm' = foldr (\v t -> congrThm (CAppF Hole (Var v)) t) thm extra
          bridged goalL goalR thm'
      (_, []) -> throwError "Internal error. The proof of a law has no chains."
      _       -> throwError $
        "The proof is made of disconnected chains: state the law as one chain, or by clauses."

-- | The goal from the proof chain @thm@, which states its first and its
-- last line: each end is equal to the goal's by the resolution of the
-- dictionary evidence.
bridged :: CoreExpr -> CoreExpr -> Theorem -> CheckerM Theorem
bridged goalL goalR thm =
  do
    tl <- end goalL (thmLeft thm)
    tr <- Kernel.symThm <$> end goalR (thmRight thm)
    t1 <- transThm tl thm
    transThm t1 tr
  where
    end goal edge = do
      r <- outcome (zoomKernel (kernelEvidence goal edge))
      case r of
        Right t -> return t
        Left _  -> throwError $
          "The proof proves other endpoints than the law for this instance." ++
          "\n  expected: " ++ prettyExpr goalL ++ "\n       ==: " ++ prettyExpr goalR ++
          "\n  proved:   " ++ prettyExpr (thmLeft thm) ++ "\n       ==: " ++ prettyExpr (thmRight thm) ++ "\n"

-- | The law as the instance with dictionary @dfun@ has to prove it, if
-- the instance and the law's arguments line up.
goalForm :: LawDef -> Id -> CheckerM (Maybe (CoreExpr, CoreExpr))
goalForm law dfun =
  do
    funcdefs <- gets (st_funcdefs . st_kernel)
    case lookup dfun funcdefs of
      Nothing   -> return Nothing
      Just body ->
        do
          let binders = fst (collectBinders body) ++ lawOwnBinds law
          r <- outcome (zoomKernel (lawGoal law dfun binders))
          return $ either (const Nothing) (\(l, r', _) -> Just (l, r')) r

-- | The instances that leave a law open and carry no chain that could
-- have proved it (those that do are reported by their chain): one entry
-- each, with what the instance was to prove and why it does not.
lawGaps :: CheckerM [DeclReport]
lawGaps = do
    open  <- zoomKernel undischargedLaws
    tried <- gets st_lawtried
    sequence [ gapOf dfun law | (dfun, law) <- open, (dfun, lawId law) `notElem` tried ]
  where
    gapOf dfun law = do
      funcdefs <- gets (st_funcdefs . st_kernel)
      field    <- lawField law dfun
      goal     <- goalForm law dfun
      let why = case lookup dfun funcdefs of
            Nothing -> "the instance is defined in another module, where its proof is out of the checker's reach."
            Just _  -> case field >>= fieldFunction of
              Just f
                | isDefaultOf (lawId law) funcdefs f ->
                    "it uses the class default of `" ++ prettyString (lawId law) ++
                    "`, which only states the law."
                | otherwise ->
                    "its definition `" ++ prettyString f ++ "` carries no proof chain."
              Nothing -> "its definition carries no proof chain."
      return DeclReport
        { dr_name  = lawId law
        , dr_args  = []
        , dr_forms = maybeToList goal
        , dr_owner = Just (lawLabel law ++ " [" ++ instanceHead dfun ++ "]")
        , dr_law   = False
        , dr_error = Just ("The instance does not prove the law: " ++ why)
        }

-- | What the definition of the instance with dictionary @dfun@ holds for
-- the method the law is stated by.
lawField :: LawDef -> Id -> CheckerM (Maybe CoreExpr)
lawField law dfun = do
    funcdefs <- gets (st_funcdefs . st_kernel)
    return $ do
      body <- lookup dfun funcdefs
      (cls, _) <- dictClassArgs (dropForAlls (idType dfun))
      k <- elemIndex (lawId law) (classMethods cls)
      fields <- dictMethodFields cls (snd (collectBinders body))
      return (fields !! k)

-- | Is the binding the class default of the method? An empty instance
-- gets a generated method binding that applies the default to its
-- dictionary.
isDefaultOf :: Id -> [FuncDef] -> Id -> Bool
isDefaultOf method funcdefs f =
  maybe False check (lookup f funcdefs)
  where
    check body =
      let (binds, inner) = collectBinders body
      in defaultMethodOf f binds == Just method
         || case collectArgs (castFree inner) of
              (Var v, _) -> isDefaultBinding v
              _          -> False
    isDefaultBinding v =
      occNameString (getOccName v) == "$dm" ++ occNameString (getOccName method)
      || maybe False (\body ->
           defaultMethodOf v (fst (collectBinders body)) == Just method)
         (lookup v funcdefs)

-- | The instance a dictionary is of: its class applied to its types.
instanceHead :: Id -> String
instanceHead dfun = prettyType (idType dfun)

-- | A law written for the reader: the method stating it, applied to the
-- value arguments of its statement.
lawLabel :: LawDef -> String
lawLabel law =
  unwords (map prettyString (lawId law : filter (not . isTyVar) (lawOwnBinds law)))


---- ANALYZE SINGLE CONVERSION
-- | Analyze one conversion of a chain: a plain line transition or a
-- case split. The same dispatch serves the branches of a split, where
-- a case line inside a branch chain is a split again.
analyzeConversion :: Conversion -> CheckerM Theorem
analyzeConversion c = case cn_split c of
  Nothing  -> analyzeConvrs c
  Just sp  -> analyzeCaseConvrs sp

-- | Analyze a plain conversion: run the compiled tactic on the
-- transition's endpoints. The theorem comes from the kernel API
-- whatever the tactic does; here the checker only verifies that it is
-- about exactly this conversion, so the tactic cannot substitute an
-- unrelated equation. This check is universal: it guards standard and
-- user tactics alike. A bare @a === b@ is proved by the trusted
-- normalizer, no tactic involved.
analyzeConvrs :: Conversion -> CheckerM Theorem
analyzeConvrs Conversion{..} = asConversion (ppAnn cn_ann) $
  case cn_ann of
    Nothing -> zoomKernel (kernelBeta cn_lhs cn_rhs)
    Just ann
      | isPostulateAnn ann -> return $ postThm cn_lhs cn_rhs
      | otherwise -> do
          tactic <- lookupTactic ann
          mthm <- zoomKernel (tactic cn_lhs cn_rhs)
          case mthm of
            Nothing -> throwError $
              "Tactic " ++ prettyString ann ++ " gave no proof."
            Just thm
              | alphaEq (thmLeft thm) cn_lhs && alphaEq (thmRight thm) cn_rhs -> return thm
              | otherwise -> throwError $
                  "Tactic " ++ prettyString ann ++ " returned a theorem about other terms:" ++
                  "\n  proved: " ++ prettyExpr (thmLeft thm) ++
                  "\n     and: " ++ prettyExpr (thmRight thm) ++
                  "\n  but the conversion is: " ++ prettyExpr cn_lhs ++
                  "\n                    ==: " ++ prettyExpr cn_rhs ++ "\n"

-- | Take a counter slot for a conversion and scope its failure: every
-- failing conversion reports where it sits (decl, position in the
-- chain) and what was tried.
asConversion :: String -> CheckerM a -> CheckerM a
asConversion what act = do
  incCnvrsCounter
  n <- gets st_cnvrs_count
  m <- totalConvs
  withScopeC ("conv " ++ show n ++ "/" ++ show m ++ ": " ++ what) $
    catchCtx n m what act

-- | Analyze a case-split conversion: the case line between the outer
-- lines, at its position in them. Every branch chain is checked like a
-- normal chain, then the kernel verifies the split's coverage and
-- glues the branches into the theorem about the outer endpoints at the
-- case position, lifted to the whole lines by 'Kernel.congrThm'; the
-- whole split sits in the scope of its own conversion counter entry.
analyzeCaseConvrs :: Split -> CheckerM Theorem
analyzeCaseConvrs sp =
  asConversion "cases" $
    do
      let ce = sp_case sp
          branchss = sp_branches sp
      unless (all (not . null) branchss) $
        throwError "Case split: every branch must contribute at least one conversion."
      js <- declJoins
      args <- currentDeclArgs
      -- the nested case lines of the branches are unrolled into cases
      -- the kernel proves together with this one
      mplan <- indPlanK (CaseProposal ce (sp_lhs sp) (sp_rhs sp))
                        (nestedProposals ce branchss)
      let usable = case mplan of
            Just plan
              | null js
              , ipVar plan `elem` args
              , length branchss == length (ipBranchIhs plan) -> Just plan
            _ -> Nothing
      thm <- case usable of
        Just plan -> do
          -- every branch works under its own hypotheses, which include
          -- the goal of each nested case of the plan
          let ihss   = ipBranchIhs plan
              others = ipOthers plan
          parts <- sequence
            [ withHypsC ihs (branchThm others steps)
            | (ihs, steps) <- zip ihss branchss ]
          let others_thmss = mapMaybe (`lookup` concatMap snd parts) [0 .. length others - 1]
          indThmK plan (map fst parts) others_thmss
        Nothing -> do
          branch_thms <- mapM (fmap fst . branchThm []) branchss
          casesThm js ce (sp_lhs sp) (sp_rhs sp) branch_thms
      return (congrThm (sp_ctx sp) thm)
  where
    -- the join points the split tree may jump into: the leading
    -- let-bindings of the declaration under analysis
    declJoins = do
      m_decl   <- gets st_declconvr_id
      funcdefs <- gets (st_funcdefs . st_kernel)
      return $ maybe [] (\d ->
        maybe [] (fst . stripLets . snd) (find ((== d) . fst) funcdefs)) m_decl

-- | The case lines of the direct branch chains of the split @main@ that
-- split on a field binder of its branches: the cases the kernel may
-- prove together with the split, one per case line. The same case line
-- met twice is proposed once.
nestedProposals :: CoreExpr -> [[Conversion]] -> [CaseProposal]
nestedProposals main =
  nubBy same . mapMaybe proposal . concat
  where
    binders = case main of
      Case _ _ _ alts -> concat [bs | Alt _ bs _ <- alts]
      _               -> []
    proposal c
      | Just sp <- cn_split c
      , Case (Var w) _ _ _ <- sp_case sp
      , w `elem` binders =
          Just CaseProposal { ca_case = sp_case sp, ca_lhs = sp_lhs sp, ca_rhs = sp_rhs sp }
      | otherwise = Nothing
    -- two case lines of the same shape have their own pattern binders
    same a b = sameCase (ca_case a) (ca_case b)

-- | Whether two case expressions are the same case line: same pattern
-- binders, which are unique to a line.
sameCase :: CoreExpr -> CoreExpr -> Bool
sameCase a b = caseBinders a == caseBinders b
  where
    caseBinders (Case _ _ _ alts) = concat [bs | Alt _ bs _ <- alts]
    caseBinders _                 = []

-- | The theorem of one branch chain of a case split, and the branch
-- theorems of the cases @others@ of the plan the chain proves (a branch
-- of the split gets the cases of the plan; any other chain none), each
-- with the index of its case in @others@.
branchThm :: [IndCase] -> [Conversion] -> CheckerM (Theorem, [(Int, [Theorem])])
branchThm others steps = do
  parts <- mapM (stepThm others) steps
  thm   <- connected (map fst parts)
  return (thm, concatMap snd parts)

-- | One conversion of a branch chain: a nested case of the plan is
-- proved by that case (its goal is in scope in the root branch) and
-- returns its branch theorems with the index of the case; any other
-- conversion is checked on its own.
stepThm :: [IndCase] -> Conversion -> CheckerM (Theorem, [(Int, [Theorem])])
stepThm others c
  | Just sp <- cn_split c
  , Just (k, kase) <- find (\(_, kase) -> sameCase (icCase kase) (sp_case sp)) (zip [0 ..] others) =
      nestedThm k kase c sp
  | otherwise = (\thm -> (thm, [])) <$> analyzeConversion c

-- | A nested case of an induction plan, as a split conversion of its
-- root branch: the step over the case line is made by the goal of the
-- case at the case position, and the branches prove the goal for their
-- constructor under the hypotheses the kernel gives them.
nestedThm :: Int -> IndCase -> Conversion -> Split -> CheckerM (Theorem, [(Int, [Theorem])])
nestedThm k kase c sp =
  asConversion "cases" $ do
    let ihss = icBranchIhs kase
        goal = caseHyp kase
    unless (length (sp_branches sp) == length ihss) $
      throwError "Internal error. Nested case with a wrong number of branches."
    parts <- sequence
      [ withHypsC ihs (branchThm [] steps)
      | (ihs, steps) <- zip ihss (sp_branches sp) ]
    step <- zoomKernel $
      kernelStep (cn_lhs c) (HypAt (sp_ctx sp) (hypLhs goal) goal) (cn_rhs c)
    return (step, [(k, map fst parts)])

-- | Chain the theorems of a branch chain: each must start where the
-- previous one ends.
connected :: [Theorem] -> CheckerM Theorem
connected []     = throwError "Internal error. Branch with no conversions."
connected (t:ts) = go t ts
  where
    go acc [] = return acc
    go acc (u:us)
      | alphaEq (thmRight acc) (thmLeft u) = transThm acc u >>= \acc' -> go acc' us
      | otherwise = throwError "Case-split branch chain is disconnected."

-- | The value parameters of the declaration under analysis. Induction
-- is allowed only when the case splits on one of them.
currentDeclArgs :: CheckerM [Id]
currentDeclArgs = do
  m_decl   <- gets st_declconvr_id
  funcdefs <- gets (st_funcdefs . st_kernel)
  return $ maybe [] (declArgs funcdefs) m_decl

-- | The stack-trace header: every failing conversion reports where
-- it sits (decl, position in the chain) and what was tried.
catchCtx :: Int -> Int -> String -> CheckerM a -> CheckerM a
catchCtx n m what act = act `catchError` \e -> do
  decl_id <- gets st_declconvr_id
  throwError $
    "conversion " ++ show n ++ "/" ++ show m ++ " of '" ++
    maybe "?" prettyString decl_id ++ "' (" ++ what ++ ") failed:\n" ++ e

-- | Number of conversions of the declaration under analysis: a split
-- conversion counts itself and each of its branch steps.
totalConvs :: CheckerM Int
totalConvs = do
  m_decl <- gets st_declconvr_id
  decls  <- gets st_declconvrs
  return $ case m_decl of
    Nothing -> 0
    Just d  -> maybe 0 (sum . map (length . convrSteps) . snd) (find ((== d) . fst) decls)

lookupTactic :: CoreExpr -> CheckerM Tactic
lookupTactic ann = do
  tactics <- gets st_tactics
  case lookup (prettyString ann) tactics of
    Just (Right t) -> return t
    Just (Left err) -> throwError err
    Nothing -> throwError $
      "Internal error. Tactic is not loaded: " ++ prettyString ann


