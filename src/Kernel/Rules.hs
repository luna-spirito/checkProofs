{-# LANGUAGE FlexibleContexts #-}

-- | Definition lookup, normalisation, rule firing and postulate registration.
module Kernel.Rules
  ( getBodyByFuncId
  , easySubstFunc
  , inlineLets
  , simplifyOptFunc
  , producesEvidence
  , resolveEvidence
  , normaliseLawGoal
  , fireRule
  , extRewrite
  , mkRulePstl
  , madePostulate
  ) where

import GHC.Core
import GHC.Core.FamInstEnv (extendFamInstEnvList, emptyFamInstEnv)
import GHC.Core.Opt.Simplify (SimplifyExprOpts(..))
import GHC.Core.Opt.Simplify.Env (getInScope, mkSimplEnv, setInScopeSet, seRuleOpts
                                 , SimplEnv(seMode))
import GHC.Core.Opt.Simplify.Utils (getUnfoldingInRuleMatch, activeRule)
import GHC.Core.Predicate (isDictTy)
import GHC.Core.SimpleOpt (defaultSimpleOpts, simpleOptExpr)
import GHC.Driver.Config.Core.Opt.Simplify (initSimplifyExprOpts)
import GHC.Plugins hiding (getModule, appPrec)
import GHC.Unit.External (ExternalPackageState(..), eucEPS, initExternalUnitCache)

import Control.Applicative ((<|>))
import Control.Monad (forM, unless, when)
import Control.Monad.Except (MonadError(..))
import Control.Monad.State.Lazy (get, gets, modify)
import Data.Generics.Uniplate.Data (universe)
import Data.List (nubBy, partition)
import Data.Maybe (catMaybes, fromJust, isJust)

import CorePretty (isDictId, nameWithMod, prettyExpr, prettyString)
import Kernel.Core (getStrById, logMsg)
import Kernel.Syntax
import Kernel.Types

-- * Definition lookup

getBodyByFuncId :: Id -> KernelM (Id, CoreExpr)
getBodyByFuncId func_id = do
  let (fl_id, stDefs) = case nameModule_maybe (idName func_id) of
        Just modl | showSDocUnsafe (ppr modl) == "ProofBase" ->
          (localiseId func_id, st_base_defs)
        _ -> (localiseId func_id, st_funcdefs)
  func_defs <- gets stDefs
  case lookup func_id func_defs of
    Just func_body -> return (fl_id, func_body)
    Nothing -> case unfoldingBody func_id of
      Just func_body -> return (fl_id, localiseOcc func_id func_body)
      Nothing -> throwError $ "Function definition not found for:\n" ++ prettyString func_id

unfoldingBody :: Id -> Maybe CoreExpr
unfoldingBody func_id =
  maybeUnfoldingTemplate (idUnfolding func_id)
    <|> maybeUnfoldingTemplate (realIdUnfolding func_id)

easySubstFunc :: CoreExpr -> Id -> CoreExpr -> CoreExpr
easySubstFunc expr fn_id fn_body = substExpr subst expr
  where
    delFunFV = mkInScopeSet $ delVarSet (exprFreeVars expr) fn_id
    subst = extendSubst (mkEmptySubst delFunFV) fn_id fn_body

inlineLets :: CoreExpr -> CoreExpr
inlineLets expr = case expr of
  Let (NonRec b rhs) body -> inlineLets (easySubstFunc body b rhs)
  _ -> mapSubexprs inlineLets expr

-- * Normalisation

simplifyOptFunc :: CoreExpr -> KernelM CoreExpr
simplifyOptFunc expr = go 0 expr
  where
    go :: Int -> CoreExpr -> KernelM CoreExpr
    go n _ | n >= 3 = throwError $
      "Unexpected expression. Expression needs too many beta-reductions. " ++
      "Default threshold = 3. Expr:\n" ++ prettyExpr expr ++ "\n"
    go n e = do
      logMsg $ "Try simplifyOptFunc n=" ++ show n ++ "\n"
      let no_lets_expr = inlineLets (simpleOptExpr defaultSimpleOpts e)
      if any isSimplRedex (universe no_lets_expr)
        then go (n + 1) no_lets_expr
        else return no_lets_expr

    isSimplRedex (App (Lam _ _) _) = True
    isSimplRedex (Case scrut _ _ _) = isConScrut scrut
    isSimplRedex _ = False

    isConScrut s = case collectArgs s of
      (Var v, _) -> isJust (isDataConId_maybe v)
      _ -> False

producesEvidence :: Id -> Bool
producesEvidence v =
  isDFunId v || isClassOpId v
  || case splitFunTy_maybe (dropForAlls (idType v)) of
       Just _ -> isDictTy (resultType (dropForAlls (idType v)))
       Nothing -> False

resolveBy :: String -> (CoreExpr -> [Id]) -> CoreExpr -> KernelM CoreExpr
resolveBy what targets = go (0 :: Int)
  where
    go n e = do
      let vs = nubBy (\a b -> getUnique a == getUnique b) (targets e)
      unfolded <- catMaybes <$> mapM unfoldIn vs
      case unfolded of
        [] -> return e
        _ -> do
          when (n >= 10) $ throwError $
            "Unexpected expression. " ++ what ++ " Expr:\n" ++ prettyExpr e ++ "\n"
          r <- simplifyOptFunc (foldl (\x f -> f x) e unfolded)
          go (n + 1) r

    unfoldIn v = do
      r <- (Right <$> getBodyByFuncId v) `catchError` (return . Left)
      case r of
        Left _ -> logMsg ("No body for evidence: " ++ prettyString v ++ "\n") >> return Nothing
        Right (fl_id, body) ->
          return $ Just (\x -> easySubstFunc (localiseOcc v x) fl_id body)

resolveEvidence :: CoreExpr -> KernelM CoreExpr
resolveEvidence = resolveBy "Dictionary evidence needs more than 10 rounds to resolve."
  (\e -> [v | v <- exprVars e, producesEvidence v])

normaliseLawGoal :: CoreExpr -> KernelM CoreExpr
normaliseLawGoal = resolveBy "Law dictionary projections need more than 10 rounds." goalTargets
  where
    goalTargets e = concatMap at (universe e)
      where
        at node = case collectArgs (noCast node) of
          (Var f, args)
            | isDictHelper f -> [f]
            | isDictSelector f
            , let dfuns = [d | a <- args, not (isTypeArg a)
                             , let (h, _) = collectArgs (noCast a)
                             , Var d <- [h], isDFunId d]
            , not (null dfuns) -> f : dfuns
          _ -> []
    isDictSelector f =
      isClassOpId f && isDictTy (resultType (dropForAlls (idType f)))
    isDictHelper f =
      not (isDFunId f) && not (isClassOpId f)
      && case splitFunTy_maybe (dropForAlls (idType f)) of
           Just _ -> isDictTy (resultType (dropForAlls (idType f)))
           Nothing -> False

-- * Rule firing

substRule :: [PostlDef] -> CoreExpr -> KernelM CoreExpr
substRule pstls expr = do
  hscEnv <- gets st_hscenv
  let opts = initSimplifyExprOpts (hsc_dflags hscEnv) (hsc_IC hscEnv)
  euc <- liftIO initExternalUnitCache
  eps <- liftIO (eucEPS euc)
  let fam_envs = (eps_fam_inst_env eps,
                  extendFamInstEnvList emptyFamInstEnv $ se_fam_inst opts)
      rules = map pstl_rule pstls
      simpl_env = mkSimplEnv (se_mode opts) fam_envs
      fv_set = foldl unionUniqSets (exprFreeVars expr) (map ruleRhsFreeVars rules)
      fv_idInfo_set = fv_set `addListToUniqSet` map pstl_fid pstls
      my_env = setInScopeSet simpl_env
                 (getInScope simpl_env `extendInScopeSetSet` fv_idInfo_set)
      ru_opts = seRuleOpts my_env :: RuleOpts
      in_scope_env = getUnfoldingInRuleMatch my_env :: InScopeEnv
      act_fun = activeRule (seMode my_env) :: Activation -> Bool
      rules_id_str = show $ map (prettyString . pstl_id) pstls
      (Var f_target, args_targetgs) = collectArgs expr
      fn_rules = filter ((== getName f_target) . ru_fn) rules
  when (null fn_rules && not (null rules)) $ do
    logMsg $ "Rule `" ++ rules_id_str ++ "` not fired.\n"
    throwError $ "Rule `" ++ rules_id_str ++ "` does not apply here." ++
      "\nThe rule rewrites about `" ++ nameWithMod (ru_fn (pstl_rule (head pstls))) ++
      "`, the rewrite site head is `" ++ nameWithMod (getName f_target) ++ "`." ++
      "\nExpr:\n" ++ prettyExpr expr ++ "\n"
  case lookupRule ru_opts in_scope_env act_fun f_target args_targetgs fn_rules of
    Nothing -> do
      logMsg $ "Rule `" ++ rules_id_str ++ "` not fired.\n"
      throwError $ "Rule `" ++ rules_id_str ++ "` not fired." ++
        "\nRule:\n" ++ prettyString pstls ++
        "\nExpr:\n" ++ prettyExpr expr ++ "\n"
    Just (applied_rule, new_expr) -> do
      logMsg $ "Rule fired:" ++ rules_id_str ++ "\n"
      return $ mkApps new_expr (drop (ruleArity applied_rule) args_targetgs)

extRewrite :: PostlDef -> CoreExpr -> KernelM (CoreExpr, [Hyp])
extRewrite pstl site = do
  r <- (Right <$> closed) `catchError` (return . Left)
  case r of
    Right x -> return x
    Left e -> do
      p <- (Right <$> etaPointwise pstl site) `catchError` (return . Left)
      case p of
        Right (Just x) -> return x
        _ -> do
          logMsg (either id (const "The site is not of a shape an eta expansion applies to.\n") p)
          hint <- missingDictionary pstl site
          throwError (e ++ hint)
  where
    closed = funextClosedPstl pstl >>= \ext_pstl -> fireRule ext_pstl site

etaPointwise :: PostlDef -> CoreExpr -> KernelM (Maybe (CoreExpr, [Hyp]))
etaPointwise pstl site =
  case collectArgs site of
    (Var _, _) | m > 0 -> Just <$> expand m in_scope [] site
    _ -> return Nothing
  where
    m = length (termArgs (pstl_lhs pstl)) - length (termArgs site)
    termArgs e = [a | a <- snd (collectArgs e), not (isTypeArg a)]
    in_scope = mkInScopeSet (exprFreeVars site) `extendInScopeSetSet`
                 mkVarSet (ruleBinders (pstl_rule pstl))
    ruleBinders rule = case rule of
      Rule { ru_bndrs = bs } -> bs
      _ -> []
    expand 0 _ ws e = do
      (rewritten, hyps) <- fireRule pstl e
      logMsg $ "Rule `" ++ prettyString (pstl_id pstl) ++ "` fired under an eta expansion.\n"
      return (etaCollapse (mkCoreLams (reverse ws) rewritten), hyps)
    expand n scope ws e = case splitFunTy_maybe (exprType e) of
      Just (_, mult, arg_ty, _) ->
        let w = uniqAway scope (mkSysLocal (fsLit "x") base mult arg_ty)
        in expand (n - 1) (extendInScopeSet scope w) (w : ws) (App e (Var w))
      Nothing -> throwError $
        "Rule `" ++ prettyString (pstl_id pstl) ++ "` is not extensionally applicable." ++
        "\nThe site is not a function of enough arguments.\n"
    base = getUnique (pstl_id pstl)

etaCollapse :: CoreExpr -> CoreExpr
etaCollapse (Lam b body)
  | (h, args) <- collectArgs body'
  , not (null args)
  , Var b' <- last args
  , b' == b
  , not (b `elemVarSet` foldr (unionVarSet . exprFreeVars) emptyVarSet (h : init args))
  = etaCollapse (mkCoreApps h (init args))
  where
    body' = etaCollapse body
etaCollapse e = e

isVarOf :: Id -> CoreExpr -> Bool
isVarOf b (Var v) = b == v
isVarOf _ _ = False

funextClosedPstl :: PostlDef -> KernelM PostlDef
funextClosedPstl pstl =
  case pstl_rule pstl of
    Rule{ru_bndrs = bndrs} -> do
      let val_bndrs = filter (\b -> not (isTyVar b) && not (isDictId b)) bndrs
          appliedToBinders e =
            let (_, args) = collectArgs e
                trailing = drop (length args - length val_bndrs) args
            in length args >= length val_bndrs
               && and (zipWith isVarOf val_bndrs trailing)
          f = etaCollapse (mkLams val_bndrs (pstl_lhs pstl))
          g = etaCollapse (mkLams val_bndrs (pstl_rhs pstl))
          kept_bndrs = filter (`notElem` val_bndrs) bndrs
          inTemplate b e = let (_, args) = collectArgs e in any (occursIn b) args
          occursIn b (Var v) = b == v
          occursIn b (Type t) = b `elemVarSet` tyCoVarsOfType t
          occursIn b (App f' a) = occursIn b f' || occursIn b a
          occursIn b (Lam _ e) = occursIn b e
          occursIn b (Tick _ e) = occursIn b e
          occursIn b (Let (NonRec _ r) e) = occursIn b r || occursIn b e
          occursIn b (Case s _ _ alts) =
            occursIn b s || any (\(Alt _ _ r) -> occursIn b r) alts
          occursIn _ _ = False
          notApplicable =
            "Rule `" ++ prettyString (pstl_id pstl) ++ "` is not extensionally applicable."
      if appliedToBinders (pstl_lhs pstl) && appliedToBinders (pstl_rhs pstl)
        then case filter (\b -> not (inTemplate b f && inTemplate b g)) kept_bndrs of
          (b:_) -> throwError $ notApplicable ++
            "\nThe rule binder `" ++ prettyString b ++
            "` does not occur on both sides of the equation.\n"
          [] -> do
            hscEnv <- gets st_hscenv
            case mkRulePstl hscEnv (pstl_id pstl) kept_bndrs (pstl_conds pstl) f g of
              Just ext_pstl -> return ext_pstl
              Nothing -> throwError $ notApplicable ++
                "\nThe eta-closed side must be a function application.\n"
        else throwError $ notApplicable ++
          "\nBoth ends of the chain must apply all value arguments of the lemma.\n"
    _ -> throwError $
      "Rule `" ++ prettyString (pstl_id pstl) ++ "` is not extensionally applicable." ++
      "\nNot a plain rewrite rule.\n"

fireRule :: PostlDef -> CoreExpr -> KernelM (CoreExpr, [Hyp])
fireRule pstl site = do
  r <- (Right <$> substRule [pstl] site) `catchError` (return . Left)
  case r of
    Right expr -> (,) expr . concat <$> mapM (condition site) (pstl_conds pstl)
    Left e -> do
      extra <- missingDictionary pstl site
      throwError $ if null extra
        then e
        else "Rule `" ++ prettyString (pstl_id pstl) ++ "` not fired." ++ extra
  where
    condition site' (method, b) = do
      st <- get
      law <- case [law | law <- st_laws st, sameId method (law_method law)] of
        (law : _) -> return law
        [] -> throwError "Internal error. A rule is conditional on a law that is not registered.\n"
      case instantiation b (pstl_lhs pstl) site' of
        Just (Right e) -> justified law e
        _ -> throwError $
          "Rule `" ++ prettyString (pstl_id pstl) ++ "` is conditional on the law `" ++
          prettyString method ++ "` at a dictionary the expression does not show.\n"

    justified law e = case collectArgs (noCast e) of
      (Var d, _) | isDFunId d -> do
        st <- get
        let proved = any (\(d', m, _) -> sameId d' d && sameId m (law_method law))
                         (st_lawinsts st)
            local = any (sameId d) (map fst (st_funcdefs st ++ st_base_defs st))
        unless proved $ throwError $
          "The law `" ++ prettyString (law_method law) ++
          "` is not proved for the instance `" ++ prettyString d ++
          "`: the proof of an instance cannot use the law it is to prove, and it cannot" ++
          " use one whose proof is not checked yet.\n" ++
          (if local then "Declare the instances it uses the laws of, with their proofs, first.\n"
                    else "This instance is defined in another module, where its proof is out of the checker's reach.\n")
        logMsg $ "Law `" ++ prettyString (law_method law) ++
                 "` at the instance dictionary " ++ prettyString d ++ ".\n"
        return []
      _ | Var v <- noCast e -> do
        logMsg $ "Law `" ++ prettyString (law_method law) ++
                 "` assumed for the dictionary " ++ prettyString v ++ ".\n"
        return [Hyp v
                   (substVars [(law_dict law, e)] (law_lhs law))
                   (substVars [(law_dict law, e)] (law_rhs law))
                   (Just (law_method law))]
      _ -> throwError $
        "Rule `" ++ prettyString (pstl_id pstl) ++ "` is conditional on the law `" ++
        prettyString (law_method law) ++ "`, which holds for a dictionary of class " ++
        prettyString (law_class law) ++ " or for an instance that proved it, and not for:\n  " ++
        prettyExpr e ++ "\n"

instantiation :: Id -> CoreExpr -> CoreExpr -> Maybe (Either String CoreExpr)
instantiation b template site = go (noCast template) (noCast site)
  where
    go t s
      | Var v <- t = if v == b then Just (Right (noCast s)) else Nothing
      | otherwise = case (collectArgs t, collectArgs s) of
          ((Var f, targs), (Var g, sargs))
            | f == g -> firstJust [go a a' | (a, a') <- zip (termArgs targs) (termArgs sargs)]
          _ -> Just (Left (prettyExpr t))
    termArgs = filter (not . isTypeArg)
    firstJust = foldr (\x acc -> maybe acc Just x) Nothing

noCast :: CoreExpr -> CoreExpr
noCast (Cast e _) = noCast e
noCast (Tick _ e) = noCast e
noCast e = e

missingDictionary :: PostlDef -> CoreExpr -> KernelM String
missingDictionary pstl site = do
  st <- get
  return $ case [(law, b) | (method, b) <- pstl_conds pstl
                          , law <- st_laws st, sameId method (law_method law)] of
    ((law, b) : _)
      | Just (Right e) <- instantiation b (pstl_lhs pstl) site
      , Just (cls, _) <- dictClassArgs (dropForAlls (exprType e))
      , cls == law_class law -> ""
      | otherwise ->
          "\nThe law `" ++ prettyString (law_method law) ++
          "` is a property of the instances of `" ++ prettyString (law_class law) ++
          "`: it holds for a call made with a dictionary of that class (a constraint" ++
          " of the proof, or of the instance being proved), and at an instance whose proof of it was checked.\n"
    [] -> ""

-- * Postulate registry

mkRulePstl :: HscEnv -> Id -> [CoreBndr] -> [(Id, Id)]
           -> CoreExpr -> CoreExpr -> Maybe PostlDef
mkRulePstl hscEnv pid binds conds lhs rhs =
  case lhs_func of
    Var fid -> Just (PostlDef pid f_infoId rule lhs rhs conds)
      where
        rule = mkRule (mainModIs (hsc_HUE hscEnv))
                       False True
                       (mkFastString ("my-rule-" ++ getStrById pid))
                       AlwaysActive
                       (getName fid)
                       binds
                       lhs_args
                       rhs
        f_infoId = modifyIdInfo (`setRuleInfo` RuleInfo [rule] emptyDVarSet) fid
    _ -> Nothing
  where
    (lhs_func, lhs_args) = collectArgs lhs

madePostulate :: Id -> Theorem -> KernelM ()
madePostulate fn_id thm = do
  (f_id, f_body) <- getBodyByFuncId fn_id
  let (pstl_binds, _) = collectBinders f_body
      (assumed, left) = partition (isJust . hyp_law) (thmCtx thm)
  unless (null left) $
    throwError $
      "Internal error. The proof still depends on hypotheses that were not discharged." ++
      concat ["\n  " ++ prettyExpr (hyp_lhs h) ++ " = " ++ prettyExpr (hyp_rhs h) | h <- left] ++ "\n"
  conds <- forM assumed $ \h -> do
    let b = hyp_binder h
    unless (any (sameId b) pstl_binds) $ throwError $
      "The proof uses a law for a dictionary that is not an argument of the declaration: " ++
      prettyString b ++ "\n  " ++ prettyExpr (hyp_lhs h) ++ " = " ++
      prettyExpr (hyp_rhs h) ++ "\n"
    return (fromJust (hyp_law h), b)
  hscEnv <- gets st_hscenv
  case mkRulePstl hscEnv f_id pstl_binds conds (thmLeft thm) (thmRight thm) of
    Nothing -> logMsg $ "Can't make postulate from `" ++ prettyString f_id ++
      "`.\n  Pstl_lhs must be of form (f e1 .. en) where f is not forall'd.\n"
    Just new_postl -> do
      logMsg $ "Made new postulate from: " ++ prettyString f_id ++ "\n"
      modify (\st -> st { st_postldefs = new_postl : st_postldefs st })
