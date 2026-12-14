{-# LANGUAGE FlexibleContexts #-}

-- | Trusted expression equality, substitution and type helpers.
module Kernel.Syntax
  ( alphaEq
  , alphaEqWithEnv
  , eraseCasts
  , mapSubexprs
  , localiseOcc
  , substVars
  , exprVars
  , resultType
  , dictClassArgs
  , sameId
  ) where

import GHC.Core
import GHC.Core.Class (Class)
import GHC.Core.Map.Type (DeBruijn(..), deBruijnize, extendCME, extendCMEs
                         , emptyCME, CmEnv, eqDeBruijnType, eqDeBruijnVar)
import GHC.Core.TyCo.Rep (Type(..))
import GHC.Plugins hiding (getModule, appPrec)

import Data.Generics.Uniplate.Data (universe)

-- * Equality

alphaEq :: CoreExpr -> CoreExpr -> Bool
alphaEq lhv rhv =
  deBruijnize l == deBruijnize r || eqZonkAny emptyCME emptyCME l r
  where
    l = eraseCasts lhv
    r = eraseCasts rhv

alphaEqWithEnv :: ([Id], [Id]) -> CoreExpr -> CoreExpr -> Bool
alphaEqWithEnv (l_vars, r_vars) lhv rhv =
  deBruijnWithEnv l l_vars == deBruijnWithEnv r r_vars
    || eqZonkAny (extendCMEs emptyCME l_vars) (extendCMEs emptyCME r_vars) l r
  where
    l = eraseCasts lhv
    r = eraseCasts rhv
    deBruijnWithEnv e vars =
      case deBruijnize e of D cm_env a -> D (extendCMEs cm_env vars) a

eqZonkAny :: CmEnv -> CmEnv -> CoreExpr -> CoreExpr -> Bool
eqZonkAny env1 env2 e1 e2 = eq && used
  where
    (eq, used) = goE env1 env2 e1 e2

andW :: (Bool, Bool) -> (Bool, Bool) -> (Bool, Bool)
andW (e1, u1) (e2, u2) = (e1 && e2, u1 || u2)

allW :: [(Bool, Bool)] -> (Bool, Bool)
allW = foldr andW (True, False)

isZonkAny :: Type -> Bool
isZonkAny (TyConApp tc _) = tc == zonkAnyTyCon
isZonkAny _ = False

hasZonkAnyT :: Type -> Bool
hasZonkAnyT t
  | isZonkAny t = True
  | otherwise = case t of
      TyConApp _ tys -> any hasZonkAnyT tys
      AppTy a b -> hasZonkAnyT a || hasZonkAnyT b
      FunTy _ w a b -> hasZonkAnyT w || hasZonkAnyT a || hasZonkAnyT b
      ForAllTy (Bndr tv _) b -> hasZonkAnyT (varType tv) || hasZonkAnyT b
      CastTy a _ -> hasZonkAnyT a
      _ -> False

hasZonkAnyE :: CoreExpr -> Bool
hasZonkAnyE e = case e of
  Var _ -> False
  Lit _ -> False
  Type t -> hasZonkAnyT t
  Coercion _ -> False
  Cast a _ -> hasZonkAnyE a
  App f x -> hasZonkAnyE f || hasZonkAnyE x
  Tick _ a -> hasZonkAnyE a
  Lam b body -> hasZonkAnyT (varType b) || hasZonkAnyE body
  Let (NonRec _ r) body -> hasZonkAnyE r || hasZonkAnyE body
  Let (Rec ps) body ->
    any (hasZonkAnyT . varType . fst) ps || any (hasZonkAnyE . snd) ps
      || hasZonkAnyE body
  Case s _ t alts -> hasZonkAnyE s || hasZonkAnyT t
    || any (\(Alt _ _ r) -> hasZonkAnyE r) alts

goE :: CmEnv -> CmEnv -> CoreExpr -> CoreExpr -> (Bool, Bool)
goE env1 env2 a b
  | not (hasZonkAnyE a || hasZonkAnyE b) = (D env1 a == D env2 b, False)
goE env1 env2 (Var v1) (Var v2) =
  (eqDeBruijnVar (D env1 v1) (D env2 v2), False)
goE _ _ (Lit l1) (Lit l2) = (l1 == l2, False)
goE env1 env2 (Type t1) (Type t2) = goT env1 env2 t1 t2
goE _ _ Coercion{} Coercion{} = (True, False)
goE env1 env2 (Cast a co1) (Cast b co2) =
  (D env1 co1 == D env2 co2, False) `andW` goE env1 env2 a b
goE env1 env2 (App f1 x1) (App f2 x2) =
  goE env1 env2 f1 f2 `andW` goE env1 env2 x1 x2
goE env1 env2 (Tick _ a) (Tick _ b) = goE env1 env2 a b
goE env1 env2 (Lam b1 a) (Lam b2 b) =
  goT env1 env2 (varType b1) (varType b2)
    `andW` (D env1 (varMultMaybe b1) == D env2 (varMultMaybe b2), False)
    `andW` goE (extendCME env1 b1) (extendCME env2 b2) a b
goE env1 env2 (Let (NonRec v1 r1) a) (Let (NonRec v2 r2) b) =
  goE env1 env2 r1 r2
    `andW` goE (extendCME env1 v1) (extendCME env2 v2) a b
goE env1 env2 (Let (Rec ps1) a) (Let (Rec ps2) b)
  | length ps1 == length ps2 =
      allW (zipWith (\(x, _) (y, _) -> goT env1 env2 (varType x) (varType y)) ps1 ps2)
        `andW` allW (zipWith (\(_, r1) (_, r2) -> goE env1' env2' r1 r2) ps1 ps2)
        `andW` goE env1' env2' a b
  | otherwise = (False, False)
  where
    env1' = extendCMEs env1 (map fst ps1)
    env2' = extendCMEs env2 (map fst ps2)
goE env1 env2 (Case s1 b1 t1 a1) (Case s2 b2 t2 a2)
  | null a1 || null a2 =
      (null a1 && null a2, False) `andW` goE env1 env2 s1 s2
        `andW` goT env1 env2 t1 t2
  | otherwise = goE env1 env2 s1 s2 `andW` altsEq b1 b2 a1 a2
  where
    altsEq x1 x2 (Alt c1 bs1 r1 : rest1) (Alt c2 bs2 r2 : rest2)
      | c1 == c2 = goE (extendCMEs env1' bs1) (extendCMEs env2' bs2) r1 r2
                      `andW` altsEq x1 x2 rest1 rest2
      | otherwise = (False, False)
      where
        env1' = extendCME env1 x1
        env2' = extendCME env2 x2
    altsEq _ _ [] [] = (True, False)
    altsEq _ _ _ _ = (False, False)
goE _ _ _ _ = (False, False)

goT :: CmEnv -> CmEnv -> Type -> Type -> (Bool, Bool)
goT _ _ t1 t2 | isZonkAny t1 || isZonkAny t2 = (True, True)
goT env1 env2 a b
  | not (hasZonkAnyT a || hasZonkAnyT b) = (eqDeBruijnType (D env1 a) (D env2 b), False)
goT env1 env2 (TyVarTy v1) (TyVarTy v2) =
  (eqDeBruijnVar (D env1 v1) (D env2 v2), False)
goT env1 env2 (AppTy f1 x1) (AppTy f2 x2) =
  goT env1 env2 f1 f2 `andW` goT env1 env2 x1 x2
goT env1 env2 (FunTy fl1 w1 a1 r1) (FunTy fl2 w2 a2 r2) =
  (fl1 == fl2, False) `andW` goT env1 env2 a1 a2 `andW` goT env1 env2 r1 r2
    `andW` (eqDeBruijnType (D env1 w1) (D env2 w2), False)
goT env1 env2 (TyConApp tc1 tys1) (TyConApp tc2 tys2)
  | tc1 == tc2, length tys1 == length tys2 =
      allW (zipWith (goT env1 env2) tys1 tys2)
  | otherwise = (False, False)
goT _ _ (LitTy l1) (LitTy l2) = (l1 == l2, False)
goT env1 env2 (ForAllTy (Bndr tv1 _) a) (ForAllTy (Bndr tv2 _) b) =
  goT env1 env2 (varType tv1) (varType tv2)
    `andW` goT (extendCME env1 tv1) (extendCME env2 tv2) a b
goT env1 env2 (CastTy a _) (CastTy b _) = goT env1 env2 a b
goT _ _ CoercionTy{} CoercionTy{} = (True, False)
goT _ _ _ _ = (False, False)

-- * Expression traversal and substitution

mapSubexprs :: (CoreExpr -> CoreExpr) -> CoreExpr -> CoreExpr
mapSubexprs f expr = case expr of
  App a b -> App (f a) (f b)
  Lam b a -> Lam b (f a)
  Let (NonRec b r) a -> Let (NonRec b (f r)) (f a)
  Let (Rec ps) a -> Let (Rec [(b, f r) | (b, r) <- ps]) (f a)
  Cast a co -> Cast (f a) co
  Tick t a -> Tick t (f a)
  Case s b t as -> Case (f s) b t [Alt c bs (f r) | Alt c bs r <- as]
  _ -> expr

eraseCasts :: CoreExpr -> CoreExpr
eraseCasts = go
  where
    go (Cast e _) = go e
    go (Tick _ e) = go e
    go e = mapSubexprs go e

localiseOcc :: Id -> CoreExpr -> CoreExpr
localiseOcc fn_id = go
  where
    uq = getUnique fn_id
    go e = case e of
      Var v | getUnique v == uq -> Var (localiseId v)
      _ -> mapSubexprs go e

substVars :: [(Var, CoreExpr)] -> CoreExpr -> CoreExpr
substVars sub e = substExpr subst e
  where
    frees = foldr (unionVarSet . exprFreeVars) (exprFreeVars e) (map snd sub)
    scope = mkInScopeSet (frees `unionVarSet` mkVarSet (map fst sub))
    subst = mkOpenSubst scope sub

exprVars :: CoreExpr -> [Id]
exprVars e = [v | Var v <- universe e]

resultType :: Type -> Type
resultType ty = case splitFunTy_maybe ty of
  Just (_, _, _, res) -> resultType res
  Nothing -> ty

dictClassArgs :: Type -> Maybe (Class, [Type])
dictClassArgs = go . dropForAlls
  where
    go t
      | Just (tc, tys) <- splitTyConApp_maybe t
      , Just cls <- tyConClass_maybe tc = Just (cls, tys)
      | Just (_, _, _, res) <- splitFunTy_maybe t = go res
      | otherwise = Nothing

sameId :: Id -> Id -> Bool
sameId a b = getUnique a == getUnique b
