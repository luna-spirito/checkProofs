{-# LANGUAGE FlexibleContexts #-}

-- | Checked proof steps and conversion checks.
module Kernel.Step
  ( kernelStep
  , kernelBeta
  , kernelEvidence
  , collectArgsNoCast
  ) where

import GHC.Core
import GHC.Plugins hiding (getModule, appPrec)

import Control.Monad (unless)
import Control.Monad.Except (MonadError(..))
import Data.List (find, unsnoc)

import CorePretty (prettyExpr, prettyRaw, prettyString)
import Kernel.Core (checkRegistered, cmpCnvrs, currentHyps, hypBinderName
                   , logMsg, plugCtx, sameHyp, withScope)
import Kernel.Rules (easySubstFunc, extRewrite, fireRule, getBodyByFuncId
                    , resolveEvidence, simplifyOptFunc)
import Kernel.Syntax (alphaEq, localiseOcc)
import Kernel.Types

-- | Validate one chain transition.
kernelStep :: CoreExpr -> Pf -> CoreExpr -> KernelM Theorem
kernelStep src proposed target = do
  (lhs, rhs, ctx) <- checkStep proposed
  if not (alphaEq lhs src)
    then throwError $
      "Internal error. Kernel derivation does not start at the chain line." ++
      "\n line: " ++ prettyExpr src ++
      "\n  lhs: " ++ prettyExpr lhs ++ "\n"
    else do
      cmpCnvrs target rhs
      return (Theorem src target ctx)
  where
    checkStep step = case step of
      DefAt ctx f_id args ->
        withScope ("DefAt " ++ prettyString f_id) $ do
          (fl_id, func_body) <- getBodyByFuncId f_id
          logMsg $ "Substitute def for function: " ++ prettyString fl_id ++ "\n"
          let subst_func = easySubstFunc (Var fl_id) fl_id func_body
          simpl_expr <- simplifyOptFunc (plugCtx ctx (mkCoreApps subst_func args))
          return (plugCtx ctx (mkCoreApps (Var f_id) args), simpl_expr, [])

      RuleAt ctx site pstl ->
        withScope ("RuleAt " ++ prettyString (pstl_id pstl)) $ do
          checkRegistered pstl
          (lookup_expr, hyps) <- fireRule pstl site
          simpl_expr <- simplifyOptFunc (plugCtx ctx lookup_expr)
          return (plugCtx ctx site, simpl_expr, hyps)

      ExtRuleAt ctx site pstl ->
        withScope ("ExtRuleAt " ++ prettyString (pstl_id pstl)) $ do
          checkRegistered pstl
          (lookup_expr, hyps) <- extRewrite pstl site
          simpl_expr <- simplifyOptFunc (plugCtx ctx lookup_expr)
          return (plugCtx ctx site, simpl_expr, hyps)

      InstAt ctx site ->
        withScope ("InstAt " ++ headFunc site) $ do
          subst_inst <- substituteInst site
          subst_simp <- simplifyOptFunc subst_inst
          subst_expr <- ordinar_subst subst_simp
          simpl_expr <- simplifyOptFunc (plugCtx ctx subst_expr)
          return (plugCtx ctx site, simpl_expr, [])

      EtaAt ctx diff_expr ->
        withScope "EtaAt" $
          case diff_expr of
            Lam v1 (App f (Var v2))
              | v1 == v2, not (v1 `elemVarSet` exprFreeVars f) ->
                  return (plugCtx ctx diff_expr, plugCtx ctx f, [])
            Lam p tree@(Case (Var p') _ _ _)
              | p == p', Just f <- caseEtaFn p tree ->
                  return (plugCtx ctx diff_expr, plugCtx ctx f, [])
            _ -> throwError $ "Error in analyzeEtaConv:\n" ++ prettyExpr diff_expr

      HypAt ctx site hyp ->
        withScope ("HypAt " ++ hypBinderName hyp) $ do
          inScope <- currentHyps
          real <- case find (sameHyp hyp) inScope of
            Just h -> return h
            Nothing -> throwError $
              "Internal error. Hypothesis used outside its branch: " ++
              hypBinderName hyp ++ "\n"
          unless (alphaEq site (hyp_lhs real)) $
            throwError $
              "Induction hypothesis does not apply at the selected site." ++
              "\n hypothesis lhs: " ++ prettyExpr (hyp_lhs real) ++
              "\n          site: " ++ prettyExpr site ++ "\n"
          return (plugCtx ctx site, plugCtx ctx (hyp_rhs real), [real])

    caseEtaFn :: Var -> CoreExpr -> Maybe CoreExpr
    caseEtaFn p tree@(Case (Var q) _ _ alts)
      | p == q
      , Just fs@(f : rest) <- mapM leafFn (treePaths [] alts)
      , all (alphaEq f) rest
      , all noTreeBndrs fs = Just f
      where
        tree_bndrs = p : treeBndrs tree
        noTreeBndrs g = not (any (`elemVarSet` exprFreeVars g) tree_bndrs)

        treeBndrs (Case _ b _ as) =
          b : concatMap (\(Alt _ bs r) -> bs ++ treeBndrs r) as
        treeBndrs _ = []

        treePaths frames (Alt (DataAlt dc) bs r : as) = case r of
          Case (Var b) _ _ inner | b `elemVarSet` mkVarSet bs ->
            treePaths (frames ++ [(dc, bs, Just b)]) inner ++ treePaths frames as
          _ -> (frames ++ [(dc, bs, Nothing)], r) : treePaths frames as
        treePaths frames (Alt _ _ r : as) = (frames, r) : treePaths frames as
        treePaths _ [] = []

        leafFn (frames, body) = do
          let (fun, args) = collectArgs body
          (fargs, rebuild) <- unsnoc args
          if rebuilds frames rebuild then Just (mkCoreApps fun fargs) else Nothing

        rebuilds ((dc, bs, mb) : more) e = case collectArgs e of
          (Var v, cargs)
            | Just dc' <- isDataConId_maybe v, dc' == dc
            , let targs = filter (not . isTypeArg) cargs
            , length targs == length bs ->
                and (zipWith slot bs targs)
            where
              slot b arg | Just b == mb = rebuilds more arg
                         | otherwise = alphaEq arg (Var b)
          _ -> False
        rebuilds _ _ = False
    caseEtaFn _ _ = Nothing

    headFunc e = case collectArgs e of
      (Var f, _) -> prettyString f
      _ -> "?"

    substituteInst expr = do
      (func_id, args) <- case collectArgs expr of
        (Var f_id, as) -> return (f_id, as)
        _ -> throwError $ "Applied expression not a function call!\nGot: " ++ prettyString expr
      func_body <- case maybeUnfoldingTemplate (idUnfolding func_id) of
        Just tmpl -> return tmpl
        Nothing -> throwError $ "No unfolding template for " ++ prettyString func_id
      let subst_selector = mkCoreApps func_body (take 2 args)
      selector_simpl <- simplifyOptFunc subst_selector
      logMsg $ "Substitute selector for instance_method: " ++ prettyString func_id ++ "\n"
      instce_id <- case collectArgs (args !! 1) of
        (Var instce_id, _) -> return instce_id
        _ -> throwError $ "Not implemented: " ++ "instance_is not var."
      (inst_id, inst_body) <- getBodyByFuncId instce_id
      let subst_inst = easySubstFunc (localiseOcc inst_id selector_simpl)
                                     (localiseId inst_id) inst_body
      selector_inst <- simplifyOptFunc subst_inst
      logMsg $ "Substitute instance for instance_method: " ++ prettyString instce_id ++ "\n"
      return $ mkCoreApps selector_inst (drop 2 args)

    ordinar_subst expr = do
      (fn_id, args) <- case collectArgsNoCast expr of
        (Var fn_id, args) -> return (fn_id, args)
        _ -> throwError $ "Not implemented: function not var.\nGot: " ++ prettyString expr
      (func_id, func_body) <- getBodyByFuncId fn_id
      let subst_func = easySubstFunc (Var fn_id) func_id func_body
      logMsg $ "Substitute instance method for inst: " ++ prettyString func_id ++ "\n"
      return $ mkCoreApps subst_func args

collectArgsNoCast :: CoreExpr -> (CoreExpr, [CoreExpr])
collectArgsNoCast = go []
  where
    go acc (App f arg) = go (arg : acc) f
    go acc (Cast e _) = go acc e
    go acc e = (e, acc)

kernelBeta :: CoreExpr -> CoreExpr -> KernelM Theorem
kernelBeta ctl e = do
  n_ctl <- simplifyOptFunc ctl
  n_e <- simplifyOptFunc e
  cmpCnvrs n_ctl n_e
  return (Theorem ctl e [])

kernelEvidence :: CoreExpr -> CoreExpr -> KernelM Theorem
kernelEvidence ctl e =
  withScope "kernelEvidence" $ do
    n_ctl <- resolveEvidence ctl
    n_e <- resolveEvidence e
    unless (alphaEq n_ctl n_e) $ logMsg $
      "After the resolution of the evidence (dictionaries shown):\n" ++
      "  " ++ prettyRaw n_ctl ++ "\n  ==?==\n  " ++ prettyRaw n_e ++ "\n"
    cmpCnvrs n_ctl n_e
    return (Theorem ctl e [])
