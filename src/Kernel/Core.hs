{-# LANGUAGE FlexibleContexts #-}

-- | Kernel state operations, contexts and basic theorem constructors.
module Kernel.Core
  ( module Kernel.Types
  , logMsg
  , withScope
  , currentHyps
  , pushHyps
  , popHyps
  , getStrById
  , sameHyp
  , unionCtx
  , unionsCtx
  , hypLhs
  , hypBinderName
  , caseHyp
  , ipVar
  , ipBranchIhs
  , ipOthers
  , icCase
  , icBranchIhs
  , plugCtx
  , mapCtxExprs
  , postThm
  , transThm
  , symThm
  , congrThm
  , cmpCnvrs
  , checkRegistered
  ) where

import GHC.Core
import GHC.Plugins hiding (getModule, appPrec)

import Control.Monad.Except (MonadError(..))
import Control.Monad.State.Lazy (gets, modify)

import CorePretty (prettyExpr, prettyString)
import Kernel.Syntax (alphaEq)
import Kernel.Types
import Log (LogNode(..))

logMsg :: String -> KernelM ()
logMsg msg = modify (\st -> st { ks_log = LogLine msg : ks_log st })

withScope :: String -> KernelM a -> KernelM a
withScope hdr act = do
  outer <- gets ks_log
  modify (\st -> st { ks_log = [] })
  r <- act `catchError` \e -> close outer [LogLine ("!! " ++ firstLine e)] >> throwError e
  close outer []
  return r
  where
    close outer extra = do
      inner <- gets ks_log
      modify (\st -> st { ks_log = LogScope hdr (extra ++ inner) : outer })
    firstLine = unwords . take 1 . lines

currentHyps :: KernelM [Hyp]
currentHyps = gets (concat . st_hyps)

pushHyps :: [Hyp] -> KernelM ()
pushHyps hyps = modify (\st -> st { st_hyps = hyps : st_hyps st })

popHyps :: KernelM ()
popHyps = do
  frames <- gets st_hyps
  case frames of
    [] -> throwError "Internal error. Hypothesis scope underflow."
    (_:fs) -> modify (\st -> st { st_hyps = fs })

getStrById :: Id -> String
getStrById v = occNameString (getOccName v)

sameHyp :: Hyp -> Hyp -> Bool
sameHyp a b = alphaEq (hyp_lhs a) (hyp_lhs b) && alphaEq (hyp_rhs a) (hyp_rhs b)

insertHyp :: Hyp -> [Hyp] -> [Hyp]
insertHyp h ctx = h : filter (not . sameHyp h) ctx

unionCtx :: [Hyp] -> [Hyp] -> [Hyp]
unionCtx = foldr insertHyp

unionsCtx :: [[Hyp]] -> [Hyp]
unionsCtx = foldr unionCtx []

hypLhs :: Hyp -> CoreExpr
hypLhs = hyp_lhs

hypBinderName :: Hyp -> String
hypBinderName = getStrById . hyp_binder

caseHyp :: IndCase -> Hyp
caseHyp c = Hyp (ic_var c) (ic_lhs c) (ic_rhs c) Nothing

ipVar :: InductionPlan -> Id
ipVar = ic_var . ip_main

ipBranchIhs :: InductionPlan -> [[Hyp]]
ipBranchIhs = ic_branches . ip_main

ipOthers :: InductionPlan -> [IndCase]
ipOthers = ip_others

icBranchIhs :: IndCase -> [[Hyp]]
icBranchIhs = ic_branches

icCase :: IndCase -> CoreExpr
icCase = ic_case

-- * Contexts

plugCtx :: Ctx -> CoreExpr -> CoreExpr
plugCtx Hole e = e
plugCtx (CAppF ctx arg) e = App (plugCtx ctx e) arg
plugCtx (CAppA f ctx) e = App f (plugCtx ctx e)
plugCtx (CLam b ctx) e = Lam b (plugCtx ctx e)
plugCtx (CCast co ctx) e = Cast (plugCtx ctx e) co
plugCtx (CCaseScrut b ty alts ctx) e = Case (plugCtx ctx e) b ty alts
plugCtx (CCaseAlt s b ty before con bs after ctx) e =
  Case s b ty (before ++ [Alt con bs (plugCtx ctx e)] ++ after)

mapCtxExprs :: (CoreExpr -> CoreExpr) -> Ctx -> Ctx
mapCtxExprs f = go
  where
    go Hole = Hole
    go (CAppF ctx arg) = CAppF (go ctx) (f arg)
    go (CAppA g ctx) = CAppA (f g) (go ctx)
    go (CLam b ctx) = CLam b (go ctx)
    go (CCast co ctx) = CCast co (go ctx)
    go (CCaseScrut b ty alts ctx) = CCaseScrut b ty (map inAlt alts) (go ctx)
    go (CCaseAlt s b ty before con bs after ctx) =
      CCaseAlt (f s) b ty (map inAlt before) con bs (map inAlt after) (go ctx)
    inAlt (Alt con bs rhs) = Alt con bs (f rhs)

-- * Basic theorem combinators

postThm :: CoreExpr -> CoreExpr -> Theorem
postThm l r = Theorem l r []

transThm :: Theorem -> Theorem -> KernelM Theorem
transThm tl tr
  | alphaEq (thmRight tl) (thmLeft tr) =
      return (Theorem (thmLeft tl) (thmRight tr)
                      (unionCtx (thmCtx tl) (thmCtx tr)))
  | otherwise = throwError $
      "Internal error. Transitivity on non-matching middle terms." ++
      "\n  " ++ prettyString (thmRight tl) ++
      "\n  " ++ prettyString (thmLeft tr) ++ "\n"

symThm :: Theorem -> Theorem
symThm thm = Theorem (thmRight thm) (thmLeft thm) (thmCtx thm)

congrThm :: Ctx -> Theorem -> Theorem
congrThm Hole thm = thm
congrThm ctx thm = Theorem (plugCtx ctx (thmLeft thm))
                           (plugCtx ctx (thmRight thm)) (thmCtx thm)

cmpCnvrs :: CoreExpr -> CoreExpr -> KernelM ()
cmpCnvrs e_cntr e | alphaEq e_cntr e = logMsg "Compare result: True\n"
cmpCnvrs e_cntr e = do
  logMsg $
    "EXPR: " ++ prettyExpr e ++ "\n" ++
    "==?==\n" ++
    "CNTR: " ++ prettyExpr e_cntr ++ "\n" ++
    "Compare result: False\n"
  throwError $ "Error. Not equal." ++
    "\n\nExpected: " ++ prettyExpr e_cntr ++
    "\n\n    Got: " ++ prettyExpr e ++ "\n"

checkRegistered :: PostlDef -> KernelM ()
checkRegistered pstl = do
  postl_defs <- gets st_postldefs
  laws <- gets st_laws
  let registered = map pstl_id postl_defs ++ map (pstl_id . law_pstl) laws
  case any (== pstl_id pstl) registered of
    True -> return ()
    False -> throwError $
      "Internal error. Firing a rule that is not in the registry: " ++ prettyString (pstl_id pstl)
