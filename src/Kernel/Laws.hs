{-# LANGUAGE FlexibleContexts #-}

-- | Type-class law registration and discharging.
module Kernel.Laws
  ( lawId
  , lawClass
  , lawPstl
  , defaultMethodOf
  , madeLaw
  , lawGoal
  , lawOwnBinds
  , dischargeLaw
  , lawRules
  , undischargedLaws
  ) where

import GHC.Core
import GHC.Core.Class (Class, classMethods, classTyVars)
import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.TyCo.Rep (Type(..))
import GHC.Core.TyCo.Subst (substTy)
import GHC.Plugins hiding (getModule, appPrec)

import Control.Monad (guard, unless)
import Control.Monad.Except (MonadError(..))
import Control.Monad.State.Lazy (get, gets, modify)
import Data.List (elemIndex, find, nubBy, partition)
import Data.Maybe (fromJust, isJust)

import CorePretty (isDictId, prettyExpr, prettyString)
import Kernel.Core (logMsg, withScope)
import Kernel.Rules (getBodyByFuncId, mkRulePstl, normaliseLawGoal)
import Kernel.Syntax (alphaEq, dictClassArgs, exprVars, sameId, substVars)
import Kernel.Types

lawId :: LawDef -> Id
lawId = law_method

lawClass :: LawDef -> Class
lawClass = law_class

lawPstl :: LawDef -> PostlDef
lawPstl = law_pstl

defaultMethodOf :: Id -> [CoreBndr] -> Maybe Id
defaultMethodOf fn_id binds = do
  dict <- find isDictId binds
  (cls, tys) <- dictClassArgs (idType dict)
  guard (length tys == length (classTyVars cls)
         && and (zipWith eqType tys (map mkTyVarTy (classTyVars cls))))
  let occ = occNameString (getOccName fn_id)
      meth_occ m = occNameString (getOccName m)
  find (\m -> occ == "$dm" ++ meth_occ m || occ == "$c" ++ meth_occ m)
       (classMethods cls)

madeLaw :: Id -> Theorem -> KernelM LawDef
madeLaw fn_id thm =
  withScope "madeLaw" $ do
    unless (null (thmCtx thm)) $
      throwError $
        "Internal error. A law must not depend on induction hypotheses." ++
        concat ["\n  " ++ prettyExpr (hyp_lhs h) ++ " = " ++ prettyExpr (hyp_rhs h) | h <- thmCtx thm] ++ "\n"
    (f_id, f_body) <- getBodyByFuncId fn_id
    let binds = fst (collectBinders f_body)
        dict = find isDictId binds
        notALaw why = throwError $ "Not a law: `" ++ prettyString f_id ++ "` " ++ why ++ "\n"
    method <- maybe (notALaw "is not a default method of a class") return
                 (defaultMethodOf f_id binds)
    cls <- case dict >>= (dictClassArgs . idType) of
      Just (cls, _) -> return cls
      Nothing -> notALaw "has no dictionary of a class among its arguments"
    let stmt_vars = exprFreeVars (thmLeft thm) `unionVarSet` exprFreeVars (thmRight thm)
    unless (maybe False (`elemVarSet` stmt_vars) dict) $
      throwError $
        "Law `" ++ prettyString method ++ "` of class " ++ prettyString cls ++
        " does not use the class dictionary, so it is not a property of its instances." ++
        "\n  " ++ prettyExpr (thmLeft thm) ++ "\n  ==\n  " ++ prettyExpr (thmRight thm) ++ "\n"
    hscEnv <- gets st_hscenv
    case mkRulePstl hscEnv method binds [(method, fromJust dict)]
                    (thmLeft thm) (thmRight thm) of
      Nothing -> throwError $
        "Law `" ++ prettyString method ++ "` must state an equation between applications of a function." ++
        "\n  " ++ prettyExpr (thmLeft thm) ++ "\n  ==\n  " ++ prettyExpr (thmRight thm) ++ "\n"
      Just pstl -> do
        logMsg $ "Made law from: " ++ prettyString f_id ++ "\n"
        let law = LawDef method cls binds (fromJust dict) (thmLeft thm) (thmRight thm) pstl
        modify (\st -> st { st_laws = law : st_laws st })
        return law

lawDictIndex :: LawDef -> Int
lawDictIndex law = fromJust (elemIndex (law_dict law) (law_binds law))

lawGoal :: LawDef -> Id -> [Id] -> KernelM (CoreExpr, CoreExpr, [Id])
lawGoal law dfun binders =
  withScope "lawGoal" $ do
    (_, d_body) <- getBodyByFuncId dfun
    let type_tvs = fst (splitForAllTyVars (idType dfun))
        d_binds = fst (collectBinders d_body)
        own = if null d_binds
                then take (length type_tvs + length (dictContext (idType dfun))) binders
                else d_binds
        d_tvs = filter isTyVar own
        d_dicts = filter (not . isTyVar) own
        from = own ++ drop (1 + lawDictIndex law) (law_binds law)
        taken = take (length binders) from
        kind b = (isTyVar b, isDictId b)
        internal why = throwError $
          "Internal error. " ++ why ++ ": " ++ prettyString dfun ++ "\n"
    (cls, tys) <- maybe (internal "not the dictionary of a class") return
                    (dictClassArgs (dropForAlls (idType dfun)))
    unless (cls == law_class law) $ internal $
      "an instance of " ++ prettyString cls ++ " for a law of " ++ prettyString (law_class law)
    unless (length type_tvs == length d_tvs) $ internal "type variables do not line up with its binders"
    unless (length binders <= length from
            && and (zipWith (\a b -> kind a == kind b) taken binders)) $
      throwError $
        "The arguments of the proof do not match the law `" ++ prettyString (law_method law) ++ "`." ++
        "\n  law:   " ++ unwords (map prettyString from) ++
        "\n  proof: " ++ unwords (map prettyString binders) ++ "\n"
    let cls_args = map (substTy (zipTvSubst type_tvs (map mkTyVarTy d_tvs))) tys
        inst = zip (classTyVars (law_class law)) (map Type cls_args)
                 ++ [(law_dict law,
                      mkCoreApps (Var dfun)
                        (map (Type . mkTyVarTy) d_tvs ++ map Var d_dicts))]
        rename = [(b, if isTyVar b then Type (mkTyVarTy b') else Var b')
                 | (b, b') <- zip taken binders]
        goal e = substVars rename (substVars inst e)
        describe e = "\n  " ++ prettyExpr e
    lhs <- normaliseLawGoal (goal (law_lhs law))
    rhs <- normaliseLawGoal (goal (law_rhs law))
    logMsg $ "Law `" ++ prettyString (law_method law) ++ "` for " ++ prettyString dfun ++ ":"
               ++ describe lhs ++ "\n  ==" ++ describe rhs ++ "\n"
    return (lhs, rhs, drop (length binders) from)

dictContext :: Type -> [Type]
dictContext = go . dropForAlls
  where
    go t
      | Just (_, _, arg, res) <- splitFunTy_maybe t = arg : go res
      | otherwise = []

lawOwnBinds :: LawDef -> [Id]
lawOwnBinds law = drop (1 + lawDictIndex law) (law_binds law)

dischargeLaw :: LawDef -> Id -> Id -> Theorem -> KernelM ()
dischargeLaw law dfun decl thm =
  withScope "dischargeLaw" $ do
    (_, body) <- getBodyByFuncId decl
    let binders = fst (collectBinders body)
        (assumed, left) = partition (isJust . hyp_law) (thmCtx thm)
        stray = [h | h <- assumed, not (any (sameId (hyp_binder h)) binders)]
    unless (null left && null stray) $ throwError $
      "Internal error. The proof of a law depends on hypotheses it may not assume.\n" ++
      concat ["\n  " ++ prettyExpr (hyp_lhs h) ++ " = " ++ prettyExpr (hyp_rhs h)
             | h <- left ++ stray] ++ "\n"
    (l, r, extra) <- lawGoal law dfun binders
    unless (null extra) $ throwError $
      "Internal error. The proof of a law leaves its arguments unapplied: " ++
      unwords (map prettyString extra) ++ "\n"
    unless (alphaEq l (thmLeft thm) && alphaEq r (thmRight thm)) $
      throwError $
        "The proof proves other endpoints than the law for this instance." ++
        "\n  expected: " ++ prettyExpr l ++ "\n       ==: " ++ prettyExpr r ++
        "\n  proved:   " ++ prettyExpr (thmLeft thm) ++ "\n       ==: " ++ prettyExpr (thmRight thm) ++ "\n"
    logMsg $ "Discharged law `" ++ prettyString (law_method law) ++
             "` for " ++ prettyString dfun ++ ".\n"
    modify (\st -> st { st_lawinsts = (dfun, law_method law, decl) : st_lawinsts st })

lawRules :: Id -> KernelM [PostlDef]
lawRules method = do
  st <- get
  let proved = [decl | (_, m, decl) <- st_lawinsts st, sameId m method]
  case [law | law <- st_laws st, sameId (law_method law) method] of
    (law : _) -> return (law_pstl law :
      [pstl | pstl <- st_postldefs st, any (`sameId` pstl_id pstl) proved])
    [] -> return []

undischargedLaws :: KernelM [(Id, LawDef)]
undischargedLaws = do
  st <- get
  let same a b = getUnique a == getUnique b
      defined = map fst (st_funcdefs st ++ st_base_defs st)
      foreign_dfuns = nubBy same
        [v | (_, body) <- st_funcdefs st, v <- exprVars body
           , isDFunId v, not (any (same v) defined)]
      dfuns = filter isDFunId defined ++ foreign_dfuns
  return [(dfun, law)
         | dfun <- dfuns
         , Just (cls, _) <- [dictClassArgs (dropForAlls (idType dfun))]
         , law <- st_laws st
         , law_class law == cls
         , not (any (\(d, m, _) -> same d dfun && same m (law_method law))
                    (st_lawinsts st))]
