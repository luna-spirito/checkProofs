{-# LANGUAGE FlexibleContexts #-}

-- | Case-split and induction checks.
module Kernel.Cases
  ( caseSplitLeaves
  , casesThm
  , indPlan
  , indThm
  ) where

import GHC.Core
import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.TyCo.Rep (Type(..), scaledThing)
import GHC.Plugins hiding (getModule, appPrec)

import Control.Monad (forM_, unless, when)
import Control.Monad.Except (MonadError(..))
import Data.List (find, intercalate)
import Data.Maybe (catMaybes, isJust)

import CorePretty (prettyExpr, prettyString)
import Kernel.Core (currentHyps, logMsg, sameHyp, unionsCtx, withScope)
import Kernel.Step (collectArgsNoCast)
import Kernel.Syntax (alphaEq, substVars)
import Kernel.Types

-- | Live leaves of a case-split tree, with the commitments of each path.
caseSplitLeaves :: [(Var, CoreExpr)] -> CoreExpr
                -> Either String [([(Var, CoreExpr)], CoreExpr)]
caseSplitLeaves js expr = do
  (js', tree) <- stripJoins js expr
  leaves <- node js' [] (exprFreeIdsList tree) tree
  Right (dedupe leaves)
  where
    stripJoins acc (Let (NonRec j rhs) body) = stripJoins ((j, rhs) : acc) body
    stripJoins _ (Let (Rec _) _) = Left "case split: recursive let in a case line"
    stripJoins acc body = Right (acc, body)

    node js rho cand body = case body of
      Let (NonRec j rhs) b -> node ((j, rhs) : js) rho cand b
      Let (Rec _) _ -> Left "case split: recursive let in the case tree"
      Case _ _ _ [] -> Right []
      _ | (Var j, jargs) <- collectArgsNoCast body
        , Just jrhs <- assoc j js ->
          let (jbs, jbody) = leadingLams [] jrhs
          in if length jbs == length jargs
               then node js rho cand (substVars (zip jbs jargs) jbody)
               else Left "case split: jump with the wrong number of arguments"
        | (lf, largs) <- collectArgsNoCast body
        , (lbs, lbody) <- leadingLams [] lf
        , not (null lbs), length lbs == length largs ->
          node js rho cand (substVars (zip lbs largs) lbody)
      Case (Var v) _ _ node_alts
        | Just w <- assoc v rho -> refine js rho cand w node_alts
        | v `elem` cand -> refine js ((v, Var v) : rho) cand (Var v) node_alts
        | otherwise -> Left ("case split: case on a binder not determined by the split:\n"
                             ++ prettyExpr body)
      Case scrut _ _ node_alts
        | (Var f, _) <- collectArgs scrut, isJust (isDataConId_maybe f) ->
            refine js rho cand scrut node_alts
        | otherwise -> Left ("case split: unsupported scrutinee:\n" ++ prettyExpr scrut)
      _ -> Right [(commit rho cand, body)]

    leadingLams acc (Lam b e) = leadingLams (b : acc) e
    leadingLams acc e = (reverse acc, e)

    refine js rho cand w alts = do
      cover w alts
      let live = case conForm w of
            Just (Right (f, _)) ->
              let matches (Alt (DataAlt c) _ _) = isDataConId_maybe f == Just c
                  matches _ = False
              in case find matches alts of
                   Just a -> [a]
                   Nothing -> filter isDefaultAlt alts
            _ -> alts
      when (null live) $ throwError
        "case split: no alternative matches the scrutinee of the case"
      concat <$> mapM (alt js rho cand w alts) live

    cover w alts = case w of
      Var u
        | any isDefaultAlt alts -> Right ()
        | otherwise ->
            case splitTyConApp_maybe (idType u) of
              Just (tc, _) | all covered (tyConDataCons tc) -> Right ()
              _ -> Left ("case split: the alternatives of the case on "
                         ++ prettyString u ++ " do not cover its type")
        where
          covered c = any matches alts
            where
              matches (Alt (DataAlt c') _ _) = dataConWorkId c' == dataConWorkId c
              matches _ = False
      _ -> Right ()

    alt js0 rho cand w alts (Alt DEFAULT [] body) =
      maybe (node js0 rho cand body)
            (\(u, cu) -> node js0 (extend rho u cu) cand body)
            (defCommit w alts)
    alt _ _ _ _ _ (Alt (LitAlt _) _ _) = Left "case split: literal alternative"
    alt js0 rho cand w _ (Alt (DataAlt c) bs body) = case conForm w of
      Just (Left u) ->
        conInst u c bs >>= \cu ->
          node js0 (extend rho u cu ++ map (\b -> (b, Var b)) bs) cand body
      Just (Right (f, args))
        | isDataConId_maybe f == Just c ->
            let targs = filter (not . isTypeArg) args
            in if length targs == length bs
                 then node js0 (extends rho (zip bs targs)) cand body
                 else Left "case split: constructor application does not match its alternative"
        | otherwise -> Right []
      Nothing -> Left ("case split: case on an undetermined term:\n" ++ prettyExpr w)

    defCommit w alts = case w of
      Var u -> case splitTyConApp_maybe (idType u) of
        Just (tc, tys) ->
          let taken c = any (\a -> case a of
                                   Alt (DataAlt c') _ _ -> getUnique c' == getUnique c
                                   _ -> False) alts
              remaining = filter (not . taken) (tyConDataCons tc)
          in case remaining of
               [c] | null (dataConRepArgTys c) ->
                 Just (u, mkCoreApps (Var (dataConWrapId c)) (map Type tys))
               _ -> Nothing
        _ -> Nothing
      _ -> Nothing

    conInst u c bs = case splitTyConApp_maybe (idType u) of
      Just (tc, tys) | tc == dataConTyCon c ->
        Right (mkCoreApps (Var (dataConWrapId c)) (map Type tys ++ map Var bs))
      _ -> Left ("case split: " ++ prettyString (dataConWrapId c)
                 ++ " does not refine " ++ prettyString u)

    conForm :: CoreExpr -> Maybe (Either Var (Id, [CoreExpr]))
    conForm (Var v) = Just (Left v)
    conForm e | (Var f, args) <- collectArgs e
              , isJust (isDataConId_maybe f) = Just (Right (f, args))
    conForm _ = Nothing

    extend rho u w = (u, w) : filter ((/= u) . fst) rho
    extends rho subs = foldl (\r (u, w) -> extend r u w) rho subs

    commit rho cand =
      [(v, w) | v <- cand, Just w <- [assoc v rho], not (isSelf v w)]
    isSelf v (Var u) = u == v
    isSelf _ _ = False

    assoc v xs = case find ((== v) . fst) xs of
      Just (_, w) -> Just w
      Nothing -> Nothing

    dedupe = foldr keep []
    keep l acc
      | any (sameLeaf l) acc = acc
      | otherwise = l : acc
    sameLeaf (s1, b1) (s2, b2) =
      alphaEq b1 b2 && length s1 == length s2 &&
      all (\(v, w) -> any (\(v', w') -> v == v' && alphaEq w w') s2) s1

casesThm :: [(Var, CoreExpr)] -> CoreExpr -> CoreExpr -> CoreExpr
         -> [Theorem] -> KernelM Theorem
casesThm js case_expr lhs rhs branch_thms = do
  leaves <- either throwError pure (caseSplitLeaves js case_expr)
  when (length leaves /= length branch_thms) $ throwError $
    "Case split: the tree has " ++ show (length leaves) ++
    " live leaves, but " ++ show (length branch_thms) ++ " branch proofs."
  mapM_ (uncurry leafCheck) (zip leaves branch_thms)
  return (Theorem lhs rhs (unionsCtx (map thmCtx branch_thms)))
  where
    leafCheck (sub, _) thm =
      let l' = substVars sub lhs
          r' = substVars sub rhs
      in unless (alphaEq (thmLeft thm) l' && alphaEq (thmRight thm) r') $
           throwError $
             "Case-split branch proves other endpoints." ++
             "\n  expected: " ++ prettyExpr l' ++ "\n       ==: " ++ prettyExpr r' ++
             "\n  proved:   " ++ prettyExpr (thmLeft thm) ++ "\n       ==: " ++ prettyExpr (thmRight thm)

-- * Induction

indPlan :: CaseProposal -> [CaseProposal] -> KernelM (Maybe InductionPlan)
indPlan main others =
  withScope "indPlan" $ do
    vmain <- verify "Induction" main
    case vmain of
      Nothing -> return Nothing
      Just kase -> do
        more <- catMaybes <$> mapM (verify "Additional case") others
        let kases = kase : more
            withIhs k = k { ic_branches = map (branchFor kases) (caseAlts (ic_case k)) }
            main' = withIhs kase
            more' = map withIhs more
        if all null (ic_branches main') && all (all null . ic_branches) more'
          then do
            logMsg $ "Induction not available: no branch gets a hypothesis. " ++
                      "A field binder gets the goal of a case on a variable of its type.\n"
            return Nothing
          else do
            logMsg $ "Induction plan on " ++ describe main' ++ more_cases more' ++ ".\n"
            return $ Just (InductionPlan main' more')
  where
    describe IndCase{ ic_var = v, ic_branches = bss } =
      "`" ++ prettyString v ++ "` (" ++ counted (length bss) "branch" "branches" ++
      ", " ++ counted (length (concat bss)) "hypothesis" "hypotheses" ++ ")"
    counted n one many = show n ++ " " ++ (if n == 1 then one else many)
    more_cases [] = ""
    more_cases [k] = " and 1 more case: " ++ describe k
    more_cases ks = " and " ++ show (length ks) ++ " more cases: " ++
                    intercalate ", " (map describe ks)

    verify what CaseProposal{ ca_case = case_expr, ca_lhs = lhs, ca_rhs = rhs } =
      case case_expr of
        Case (Var v) _ _ alts -> do
          let goalHasV = v `elemVarSet` exprFreeVars lhs
                      || v `elemVarSet` exprFreeVars rhs
          if not goalHasV
            then unavailable what "the split variable does not occur in the goal"
            else case splitTyConApp_maybe (idType v) of
              Nothing -> unavailable what "the split variable is not of a data type"
              Just (tc, _) -> case shapeError tc alts of
                Just why -> unavailable what why
                Nothing
                  | not (positiveData tc) ->
                      unavailable what "the data type has a recursive occurrence that is neither a field nor a whole argument of one"
                  | otherwise -> do
                      mleaves <- case caseSplitLeaves [] case_expr of
                        Left e -> unavailable what ("case split: " ++ e)
                        Right leaves -> return (Just leaves)
                      case mleaves of
                        Nothing -> return Nothing
                        Just leaves
                          | length leaves /= length alts ->
                              unavailable what "the case has nested pattern matches"
                          | not (all (onlySplitVar v) leaves) ->
                              unavailable what "the case refines a nested pattern"
                          | otherwise -> return $ Just (IndCase v case_expr lhs rhs [])
        _ -> unavailable what "the line is not a single case on a variable"

    unavailable what why = do
      logMsg $ what ++ " not available: " ++ why ++ ".\n"
      return Nothing

    shapeError tc alts
      | isNewTyCon tc = Just "newtypes are not supported"
      | isFamilyTyCon tc = Just "type/data families are not supported"
      | not (all isVanillaDataCon (tyConDataCons tc)) =
          Just "GADT-style data constructors are not supported"
      | not (all altBodyFlat alts) = Just "the case has nested pattern matches"
      | not (all (simpleAlt tc) alts) =
          Just "an alternative is not a constructor pattern with all fields bound"
      | not (covers tc alts) =
          Just "the alternatives do not list every constructor exactly once"
      | otherwise = Nothing

    onlySplitVar v (sub, _) = all ((== v) . fst) sub

    simpleAlt tc (Alt (DataAlt dc) bs _) =
      dataConTyCon dc == tc && length bs == dataConRepArity dc
    simpleAlt _ _ = False

    altBodyFlat (Alt _ _ body) = noNestedCase body
    noNestedCase (Let (NonRec _ _) body) = noNestedCase body
    noNestedCase Case{} = False
    noNestedCase _ = True

    covers tc alts =
      let cons = [dc | Alt (DataAlt dc) _ _ <- alts]
          allCons = tyConDataCons tc
      in length cons == length allCons
         && all (\c -> length (filter (== c) cons) == 1) allCons

    caseAlts (Case _ _ _ alts) = alts
    caseAlts _ = []

    branchFor kases (Alt _ bs _) = concat [goal b k | b <- bs, k <- kases]

    goal b k
      | eqType (idType b) (idType (ic_var k)) =
          [Hyp b (substVars [(ic_var k, Var b)] (ic_lhs k))
               (substVars [(ic_var k, Var b)] (ic_rhs k)) Nothing]
      | otherwise = []

    positiveData tc =
      let tys = mkTyVarTys (tyConTyVars tc)
      in all (all (positiveField tc) . fieldTys tys) (tyConDataCons tc)
    fieldTys tys dc = map scaledThing (dataConInstArgTys dc tys)
    viewTy ty = maybe ty id (coreView ty)

    positiveField tc ty = case viewTy ty of
      TyConApp tc' tys
        | tc' == tc -> not (any (occursTyCon tc) tys)
        | otherwise -> all (wholeArg tc) tys
      _ -> not (occursTyCon tc ty)

    wholeArg tc a =
      not (occursTyCon tc a) ||
      case viewTy a of
        TyConApp tc' tys -> tc' == tc && not (any (occursTyCon tc) tys)
        _ -> False

    occursTyCon tc ty = case viewTy ty of
      TyVarTy _ -> False
      AppTy f a -> occursTyCon tc f || occursTyCon tc a
      TyConApp tc' tys -> tc' == tc || any (occursTyCon tc) tys
      ForAllTy _ t -> occursTyCon tc t
      FunTy _ _ a b -> occursTyCon tc a || occursTyCon tc b
      CastTy t _ -> occursTyCon tc t
      CoercionTy _ -> False
      LitTy _ -> False

indThm :: InductionPlan -> [Theorem] -> [[Theorem]] -> KernelM Theorem
indThm plan branch_thms others_thmss =
  withScope "indThm" $ do
    let main = ip_main plan
        others = ip_others plan
        own = concat (ic_branches main) ++ concat (concatMap ic_branches others)
    in_scope <- currentHyps
    let outer = filter (\h -> not (any (sameHyp h) own)) in_scope
        available ihs h = isJust (hyp_law h) || any (sameHyp h) ihs || any (sameHyp h) outer
        checkCtx what ihs thm =
          let stray = filter (not . available ihs) (thmCtx thm)
          in unless (null stray) $
               throwError $
                 "Induction " ++ what ++ " used a hypothesis that is not available in it." ++
                 concat ["\n  " ++ prettyExpr (hyp_lhs h) ++ " = " ++ prettyExpr (hyp_rhs h) | h <- stray] ++ "\n"
        checkCase k kase thms = do
          when (length thms /= length (ic_branches kase)) $
            throwError $
              "Induction: case " ++ show k ++ " has " ++ show (length (ic_branches kase)) ++
              " branches, but " ++ show (length thms) ++ " branch proofs were given."
          forM_ (zip [1 :: Int ..] (zip (ic_branches kase) thms)) $ \(i, (ihs, thm)) ->
            checkCtx ("branch " ++ show i ++ " of case " ++ show k) ihs thm
          casesThm [] (ic_case kase) (ic_lhs kase) (ic_rhs kase) thms
    when (length others_thmss /= length others) $
      throwError $
        "Induction: the plan has " ++ show (length others) ++
        " other cases, but " ++ show (length others_thmss) ++ " case proofs were given."
    sequence_ [checkCase k kase thms
              | (k, (kase, thms)) <- zip [2 :: Int ..] (zip others others_thmss)]
    thm <- checkCase (1 :: Int) main branch_thms
    return thm { thmCtx = filter (\h -> not (any (sameHyp h) own)) (thmCtx thm) }
