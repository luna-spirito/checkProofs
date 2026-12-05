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
import Control.Monad (filterM, unless)
import Data.Maybe (maybeToList)
import Data.Generics.Uniplate.Data (universe)
import Data.Functor ((<&>))
import Data.List (find, isPrefixOf, nubBy, unsnoc, partition)
import Data.Function (on)
import Unsafe.Coerce (unsafeCoerce)

import Kernel
    ( Theorem, thmLeft, thmRight
    , alphaEq, postThm, prettyExpr
    , KernelST(..), KernelM
    , getStrById, inlineLets, FuncDef
    , kernelBeta
    , caseSplitLeaves, substVars
    , InductionPlan, Hyp, ipVar, ipBranchIhs
    , indPlan, indThm, pushHyps, popHyps
    )
import qualified Kernel (transThm, madePostulate, casesThm)
import AstInfo
import Log ( LogNode(..), renderLog )
import PrettyString (prettyString, prettyStringReport)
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
  st_tactics      :: [(String, Either String Tactic)]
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

indPlanK :: CoreExpr -> CoreExpr -> CoreExpr -> CheckerM (Maybe InductionPlan)
indPlanK ce lhs rhs = zoomKernel $ Kernel.indPlan ce lhs rhs

indThmK :: InductionPlan -> [Theorem] -> CheckerM Theorem
indThmK plan brs = zoomKernel $ Kernel.indThm plan brs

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
    st_hyps      = []
  },
  st_declconvrs   = sortedDeclConvrs,
  st_cnvrs_count  = 0,
  st_declconvr_id = Nothing,
  st_tactics      = []
  -- TODO. maybe add st_counter = CheckerCounter{}
}
  where
  binds    = map (fmap inlineLets) $ flattenBinds (concat dep_binds ++ core_binds)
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
-- annotation, if any) or a bare case line recognized as a case
-- split (with its per-leaf branch chains).
data Elem = ELine CoreExpr (Maybe CoreExpr) | ECase CoreExpr [[Conversion]]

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

  chainConvs js = go . chainElems js
    where
    go (ELine l ann : rest)
      | maybe False isQedAnn ann = go rest
      | otherwise = case rest of
          ELine l' _   : rest' -> mkConv l l' ann Nothing : go rest
          ECase ce brs : rest' -> splitConv l ce brs rest'
          []                   -> []
    go (ECase _ _ : _) = []   -- a chain never starts with a case line
    go [] = []
    splitConv l ce brs rest = case rest of
      -- no goal line after the split: the branch endpoint checks
      -- against the case expression fail in the analysis
      ELine l' _ : rest' -> mkConv l l' Nothing (Just (ce, brs)) : go rest
      _                  -> mkConv l ce Nothing (Just (ce, brs)) : go rest

  mkConv lhs rhs ann mb_split = Conversion
    { cn_lhs = lhs, cn_rhs = rhs, cn_ann = ann, cn_split = mb_split }

  chainElems js e
    | isEqqApp e = case collectArgs e of
        (Var _, _ : left : right : _) -> chainElems js left ++ [lineElem js right]
        _ -> []
    | otherwise = [lineElem js e]
  -- a bare case line with a recognized split shape and a non-empty
  -- chain in every branch is a case-split element; any other line is
  -- a normal chain member (an annotated case line fails honestly as
  -- a normal conversion)
  lineElem js e = case toLine e of
    (e', Nothing) | Just brs <- splitBrs js e' -> ECase e' brs
    (e', ann) -> ELine e' ann
  splitBrs js e = let (js', ce) = stripLets e in case ce of
    Case {} | Just brs <- caseBranches (js ++ js') ce
            , all (not . null) brs -> Just brs
    _ -> Nothing

  -- branch chains of a split line: the live leaves of its tree, each
  -- leaf's chain substituted along its path commitments; the kernel
  -- service 'casesThm' computes the expected endpoints with the very
  -- same substitution
  caseBranches js ce = case caseSplitLeaves js ce of
    Right leaves -> Just [ branchChain sub (chainLines body) | (sub, body) <- leaves ]
    Left _       -> Nothing
  branchChain sub = go
    where
    go ((l, ann) : rest@((l', _) : _))
      | maybe False isQedAnn ann = go rest
      | otherwise = mkConv (substVars sub l) (substVars sub l') ann Nothing : go rest
    go _ = []

  chainLines e
    | isEqqApp e = case collectArgs e of
        (Var _, _ : left : right : _) -> chainLines left ++ [toLine right]
        _ -> []
    | otherwise = [toLine e]
  toLine e = case collectArgs e of
    (Var v, _ : line : ann : _)
      | getStrById v == "--." -> (fst (stripTrailingAnn line), Just ann)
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
analyzeModuleSt :: CheckerST -> IO (String, [(Id, Theorem)])
analyzeModuleSt checkerST =

  do
    result <- mapPassStM runChecker (st_declconvrs checkerST) checkerST
    return ( prettyStringReport (toReport result)
           , [ (rid, thm) | (Right (rid, thms), _) <- result, thm <- thms ] )

  where
    runChecker x = runStateT (runExceptT (analyzeDeclCnvrs x))
    -- one entry per processed declaration, in processing (dependency)
    -- order; the state records which declaration the result is about
    toReport = map toEntry
    toEntry (res, st) = DeclReport
      { dr_name  = decl_id,
        dr_args  = declArgs (st_funcdefs (st_kernel st)) decl_id,
        dr_forms = either (const attempt) (map thmForm . snd) res,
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
        attempt = [(cn_lhs (head cnvrs), cn_rhs (last cnvrs))]
        decl_id = case st_declconvr_id st of
          Just d  -> d
          Nothing -> error "Have report entry but no st_declconvr_id"
        cnvrs = case find ((== decl_id) . fst) (st_declconvrs st) of
          Just (_, cs) -> cs
          Nothing      -> error "Have report entry but no st_declconvrs"

    analyzeDeclCnvrs :: DeclConversions -> CheckerM (Id, [Theorem])
    analyzeDeclCnvrs (decl_id, cnvrs) =
      withScopeC ("decl " ++ prettyString decl_id ++
                  " (" ++ show (length cnvrs) ++ " conversions)") $
      do
        newDeclCnvrs decl_id
        transitions <- mapM analyzeOne cnvrs
        thms        <- chainThms transitions
        mapM_ (madePostulate decl_id) thms
        return (decl_id, thms)
      where
        analyzeOne c = case cn_split c of
          Nothing             -> analyzeConvrs c
          Just (ce, branchss) -> analyzeCaseConvrs c ce branchss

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


---- ANALYZE SINGLE CONVERSION
-- | Main function entry for analyzing single conversion: take its
-- counter slot and dispatch on the kind.
analyzeConvrs :: Conversion -> CheckerM Theorem
analyzeConvrs c =
  do
    incCnvrsCounter
    n <- gets st_cnvrs_count
    m <- totalConvs
    analyzeConvrsAt n m c

-- | Analyze a plain conversion: run the compiled tactic on the
-- transition's endpoints. The theorem comes from the kernel API
-- whatever the tactic does; here the checker only verifies that it is
-- about exactly this conversion, so the tactic cannot substitute an
-- unrelated equation. This check is universal: it guards standard and
-- user tactics alike.
analyzeConvrsAt :: Int -> Int -> Conversion -> CheckerM Theorem
analyzeConvrsAt n m Conversion{..} =
  withScopeC ("conv " ++ show n ++ "/" ++ show m ++ ": " ++ ppAnn cn_ann) $
    catchCtx n m (ppAnn cn_ann) $
      case cn_ann of
        -- bare @a === b@: proved by the trusted normalizer, no
        -- tactic involved; failing compare lands in the log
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

-- | Analyze a case-split conversion: the case line between the outer
-- lines. Every branch chain is checked like a normal chain, then the
-- kernel verifies the split's coverage and glues the branches into
-- the theorem about the outer endpoints; the whole split sits in the
-- scope of its own conversion counter entry.
analyzeCaseConvrs :: Conversion -> CoreExpr -> [[Conversion]] -> CheckerM Theorem
analyzeCaseConvrs conv ce branchss =
  do
    incCnvrsCounter
    n <- gets st_cnvrs_count
    m <- totalConvs
    withScopeC ("conv " ++ show n ++ "/" ++ show m ++ ": cases") $
      catchCtx n m "cases" $
        do
          unless (all (not . null) branchss) $
            throwError "Case split: every branch must contribute at least one conversion."
          js <- declJoins
          args <- currentDeclArgs
          mplan <- indPlanK ce (cn_lhs conv) (cn_rhs conv)
          let usable = case mplan of
                Just plan
                  | null js
                  , ipVar plan `elem` args
                  , length branchss == length (ipBranchIhs plan) -> Just plan
                _ -> Nothing
          case usable of
            Just plan -> do
              let ihss = ipBranchIhs plan
              branch_thms <- sequence
                [ withHypsC ihs (branchThm steps)
                | (ihs, steps) <- zip ihss branchss ]
              indThmK plan branch_thms
            Nothing -> do
              branch_thms <- mapM branchThm branchss
              casesThm js ce (cn_lhs conv) (cn_rhs conv) branch_thms
  where
    branchThm steps = mapM analyzeConvrs steps >>= connected
    connected []     = throwError "Internal error. Branch with no conversions."
    connected (t:ts) = go t ts
      where
        go acc [] = return acc
        go acc (u:us)
          | alphaEq (thmRight acc) (thmLeft u) = transThm acc u >>= \acc' -> go acc' us
          | otherwise = throwError "Case-split branch chain is disconnected."
    -- the join points the split tree may jump into: the leading
    -- let-bindings of the declaration under analysis
    declJoins = do
      m_decl   <- gets st_declconvr_id
      funcdefs <- gets (st_funcdefs . st_kernel)
      return $ maybe [] (\d ->
        maybe [] (fst . stripLets . snd) (find ((== d) . fst) funcdefs)) m_decl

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
    Just d  -> maybe 0 (sum . map convCount . snd) (find ((== d) . fst) decls)
  where
    convCount c = 1 + maybe 0 (sum . map length . snd) (cn_split c)

lookupTactic :: CoreExpr -> CheckerM Tactic
lookupTactic ann = do
  tactics <- gets st_tactics
  case lookup (prettyString ann) tactics of
    Just (Right t) -> return t
    Just (Left err) -> throwError err
    Nothing -> throwError $
      "Internal error. Tactic is not loaded: " ++ prettyString ann


