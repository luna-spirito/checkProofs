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
import GHC.Core.Predicate ( isDictId )
import GHC.Plugins hiding (L, getModule)
import Control.Monad.IO.Class (MonadIO)

import System.FilePath ((</>), takeExtension)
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
import Control.Monad (filterM)
import Data.Maybe (maybeToList)
import Data.Generics.Uniplate.Data (universe)
import Data.Functor ((<&>))
import Data.List (find, isPrefixOf, nubBy)
import Data.Function (on)
import Unsafe.Coerce (unsafeCoerce)

import Kernel
    ( Theorem, thmLeft, thmRight
    , alphaEq, postThm
    , KernelST(..), KernelM
    , getStrById, inlineLetsIgnoreCast, FuncDef
    )
import qualified Kernel (transThm, madePostulate, logMsg)
import AstInfo
import PrettyString (prettyString, prettyStringReport)
import Tactic (Tactic)
import SortDecls ( sorteDeclConvrs )


proofbasePath :: FilePath
proofbasePath = "src" </> "ProofBase.hs"

-- | The checker log; tactics and kernel emit lines via 'logMsg' into
-- the state and 'analyzeModuleSt' flushes them here.
logPath :: FilePath
logPath = "logs" </> "app.txt"

-- | Write directly to the log file, outside the checker monad.
logMsg' :: MonadIO m => String -> m ()
logMsg' message = liftIO $ appendFile logPath (message ++ "\n")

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
    -- Keep rewrite rules on under the interpreter backend: by default it
    -- drops optimization flags (see its "unoptimized-core-for-interpreter"
    -- warning), and then postulate rules never fire.
    let dflags = (gopt_unset (gopt_set dflags' Opt_EnableRewriteRules)
                    Opt_UnoptimizedCoreForInterpreter)
          { backend = interpreterBackend
          , ghcLink = LinkInMemory
          , packageDBFlags =
              [PackageDB (PkgDbPath db) | db <- maybeToList pkgDb ++ storeDbs]
                ++ packageDBFlags dflags'
          , packageFlags = maybe [] (const [exposeCheckProofs]) pkgDb
                             ++ packageFlags dflags'
          }
    _ <- setSessionDynFlags dflags

    let analyzing_file_str = "ANALUZING FILE: " ++ filePath ++ "\n"
    liftIO $ writeFile logPath analyzing_file_str
    (mg_main, mg_base) <- getModulesGuts filePath
    -- The session record captured now (after the load) carries the
    -- home package table of the linked modules; the tactic loader
    -- compiles expressions against it.
    session <- getSession

    -- create State
    let astState = getState session (mg_binds mg_main) (mg_binds mg_base)
    astState' <- liftIO $ resolveTactics astState
    (report, theorems) <- liftIO $ analyzeModuleSt astState'

    logMsg' "\n===== The End: App/Main ====="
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



-- | Get Module guts for provided file and ProofsBase.hs
getModulesGuts :: GhcMonad m => String -> m (ModGuts, ModGuts)
getModulesGuts filePath =
  do
    targets <- mapM (\fp -> guessTarget fp Nothing Nothing) [filePath, proofbasePath]
    setTargets targets
    _ <- load LoadAllTargets

    modGraph <- depanal [] False
    mg_base  <-
      case find (\m -> "ProofBase" == showSDocUnsafe (ppr (moduleName (ms_mod m)))) $ mgModSummaries modGraph of
        Just ms -> getModGuts ms
        Nothing -> error $ "Error. Module `ProofBase` not found. All modules:\n" ++ showSDocUnsafe (ppr (map (moduleName . ms_mod) (mgModSummaries modGraph)))
    mg_main <-
      case filter (\m -> "ProofBase" /= showSDocUnsafe (ppr (moduleName (ms_mod m)))) $ mgModSummaries modGraph of
        [ms] -> getModGuts ms
        _    -> error "Error. Expected to find single NOT `ProofBase` Module"
    return (mg_main, mg_base)
  where
    getModGuts :: GhcMonad m => ModSummary -> m ModGuts
    getModGuts ms = parseModule ms >>= typecheckModule >>= desugarModule <&> dm_core_module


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

  -- | Log lines, most recent first; kernel lines are spliced in by
  -- 'zoomKernel' so the order stays chronological.
  st_log          :: [String],

  -- | Tactics of the proof module, keyed by the pretty print of their
  -- annotation expression. Left is a load error, reported when the
  -- tactic is applied. Filled by 'resolveTactics'.
  st_tactics      :: [(String, Either String Tactic)]
}

-- | Checker monad.
type CheckerM = ExceptT String (StateT CheckerST IO)

-- | Run a kernel computation on the embedded kernel state, splicing
-- its log lines into the checker log in order.
zoomKernel :: KernelM a -> CheckerM a
zoomKernel kma =
  do
    ks <- gets st_kernel
    (res, ks') <- liftIO $ runStateT (runExceptT kma) ks { ks_log = [] }
    modify (\st -> st { st_kernel = ks' { ks_log = [] }
                      , st_log    = ks_log ks' ++ st_log st })
    either throwError return res

-- Kernel API lifted into the checker monad.
logMsg :: String -> CheckerM ()
logMsg = zoomKernel . Kernel.logMsg

transThm :: Theorem -> Theorem -> CheckerM Theorem
transThm tl tr = zoomKernel $ Kernel.transThm tl tr

madePostulate :: Id -> Theorem -> CheckerM ()
madePostulate fn_id thm = zoomKernel $ Kernel.madePostulate fn_id thm

-- | Get Checker state
getState :: HscEnv -> CoreProgram -> CoreProgram -> CheckerST
getState hscEnv core_binds base_binds = CheckerST {
  st_kernel = KernelST {
    st_funcdefs  = binds,
    st_base_defs = flattenBinds base_binds,
    st_postldefs = [],
    st_hscenv    = hscEnv,
    ks_log       = []
  },
  st_declconvrs   = sortedDeclConvrs,
  st_cnvrs_count  = 0,
  st_declconvr_id = Nothing,
  st_log          = [],
  st_tactics      = []
  -- TODO. maybe add st_counter = CheckerCounter{}
}
  where
  binds    = map (fmap inlineLetsIgnoreCast) $ flattenBinds core_binds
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
    [ (prettyString (cn_ann cnvr), cn_ann cnvr)
    | (_, cnvrs) <- st_declconvrs st, cnvr <- cnvrs
    , not (isPostulateAnn (cn_ann cnvr)) ]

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

-- | Helper function for collecting conversions from function defenition
collectConvrs :: FuncDef -> [DeclConversions]
collectConvrs (f_id, f_body) = case map getConvrs pairs_skip_lhe_qed of
    []      -> []
    convrs  -> [(f_id, convrs)]
  where
  argAddInfo = [(argExpr, argComm) |
    (App (App (App (Var exprName) _) argExpr) argComm) <- universe f_body,
    "--." <- [getStrById exprName] ]
  pairs  = zip argAddInfo (drop 1 argAddInfo)
  pairs_skip_lhe_qed = filter (\((_, v_cmnt), _) -> not (isQedAnn v_cmnt)) pairs
  getConvrs ((lhe, c1), (rhe, _)) = Conversion lhe rhe c1
---- END COLLECTING AST STATE


---- UTILS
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


mapPassStM :: (Monad m) => (a -> s -> m (b, s)) -> [a] -> s -> m [(b, s)]
mapPassStM _ [] _ = return []
mapPassStM f (a:as) s = do
  r@(_, s1) <- f a s
  (r :) <$> mapPassStM f as s1


incCnvrsCounter :: CheckerM ()
incCnvrsCounter =
  do
    modify (\st -> st { st_cnvrs_count = st_cnvrs_count st + 1 })
    cnvrs_count <- gets st_cnvrs_count
    decl_id     <- gets st_declconvr_id
    logMsg $ "\n----------------\n" ++
      "Start analyzing: decl=`" ++ prettyString decl_id ++ "` conversion=" ++ show cnvrs_count ++ "\n"

newDeclCnvrs :: Id -> CheckerM ()
newDeclCnvrs decl_id = modify (\st -> st { st_cnvrs_count = 0, st_declconvr_id = Just decl_id })


------ Analyze
-- | Main analyzing entry function. Returns the report printed by
-- 'checkProofs' and the kernel-built theorem of every proved decl.
analyzeModuleSt :: CheckerST -> IO (String, [(Id, Theorem)])
analyzeModuleSt checkerST =

  do
    result <- mapPassStM runChecker (st_declconvrs checkerST) checkerST
    -- flush the log accumulated in the state (oldest first), with the
    -- full report as the closing line
    let final_st = if null result then checkerST else snd (last result)
        report   = toReport result
    liftIO $ appendFile logPath $
      unlines (reverse (st_log final_st)) ++
      prettyStringReport report
    return ( prettyStringReport report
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
        dr_error = either Just (const Nothing) res
      }
      where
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
      do
        newDeclCnvrs decl_id
        logMsg $ "\n-----------------------------\n" ++
          "Start analyze declConversion: " ++ prettyString decl_id ++ "\n"
        transitions <- mapM analyzeConvrs cnvrs
        thms        <- chainThms transitions
        mapM_ (madePostulate decl_id) thms
        return (decl_id, thms)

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
-- | Main function entry for analyzing single conversion: run the
-- compiled tactic on the transition's endpoints. The theorem comes
-- from the kernel API whatever the tactic does; here the checker
-- only verifies that it is about exactly this conversion, so the
-- tactic cannot substitute an unrelated equation. This check is
-- universal: it guards standard and user tactics alike.
analyzeConvrs :: Conversion -> CheckerM Theorem
analyzeConvrs Conversion{..} =
  do
    incCnvrsCounter
    if isPostulateAnn cn_ann
      then return $ postThm cn_lhs cn_rhs
      else do
        tactic <- lookupTactic
        mthm <- zoomKernel (tactic cn_lhs cn_rhs)
        case mthm of
          Nothing -> throwError $
            "Tactic " ++ prettyString cn_ann ++ " gave no proof."
          Just thm
            | alphaEq (thmLeft thm) cn_lhs && alphaEq (thmRight thm) cn_rhs -> return thm
            | otherwise -> throwError $
                "Tactic " ++ prettyString cn_ann ++ " returned a theorem about other terms:" ++
                "\n  proved: " ++ prettyString (thmLeft thm) ++
                "\n     and: " ++ prettyString (thmRight thm) ++
                "\n  but the conversion is: " ++ prettyString cn_lhs ++
                "\n                    ==: " ++ prettyString cn_rhs ++ "\n"
  where
    lookupTactic = do
      tactics <- gets st_tactics
      case lookup (prettyString cn_ann) tactics of
        Just (Right t) -> return t
        Just (Left err) -> throwError err
        Nothing -> throwError $
          "Internal error. Tactic is not loaded: " ++ prettyString cn_ann


