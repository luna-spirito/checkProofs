{-# LANGUAGE LambdaCase, FlexibleContexts #-}
{-|
Module      : Tactic
Description : The tactic type, the kernel API available to tactics and the standard tactic library.
License     : MIT

A tactic proves one chain transition: given the current and the next
line of a conversion chain it must return a kernel theorem between
exactly those endpoints. The checker ("CheckProofs") verifies the
endpoints, so a tactic — standard or user-defined — cannot substitute
an unrelated equation; it can only make a proof fail.

The standard tactics ('def', 'prop', 'extProp', 'inst', 'eta', 'beta',
'defRec', 'rec') are ordinary 'Tactic' values built on the trusted
kernel API, exactly like the tactics a proof module defines itself.
-}
module Tactic
  ( -- * The tactic type
    Tactic, asTactic, attempt
    -- * Kernel API available to tactics
  , KernelM, logMsg, Theorem, thmLeft, thmRight
  , kernelStep, kernelBeta, postThm, transThm, symThm
  , Pf(..), Ctx(..), alphaEq, prettyString, prettyExpr
    -- * Chain markers
  , qed, postulate
    -- * Standard tactics
  , def, defRec, prop, extProp, inst, beta, eta, reversed, tryBothWays
  , rec, recNamed
    -- * Site selection helpers
  , firstDiff, nAppearance
  ) where

import qualified Language.Haskell.TH.Syntax as TH
import GHC.Plugins hiding (getModule)
import Control.Monad.Except (MonadError(..))
import Control.Monad.State.Lazy (gets)
import Control.Applicative ((<|>))
import Data.Bifunctor (bimap)
import Data.Functor ((<&>))
import Data.List (intercalate)

import Kernel
import AstInfo (NameRef(..), nameMatchesId)


---- THE TACTIC TYPE

-- | A tactic proves one chain transition: @l@ is the current line of
-- the chain, @r@ the next one. @Just thm@ must relate exactly those
-- endpoints (@thmLeft thm ≡ l@, @thmRight thm ≡ r@, up to
-- alpha-equality); anything else the checker rejects. @Nothing@ or an
-- error just fails the conversion.
type Tactic = CoreExpr -> CoreExpr -> KernelM (Maybe Theorem)

-- | Identity on tactics: annotates the value's type at the
-- definition site.
asTactic :: Tactic -> Tactic
asTactic t = t

-- | Run a theorem-producing computation as a tactic: an error becomes
-- \"no proof\". The attempt is logged as a scope; what it died of
-- stays visible in the tree even though the error is swallowed.
attempt :: KernelM Theorem -> KernelM (Maybe Theorem)
attempt ma = withScope "attempt" $
  (Just <$> ma) `catchError` \e ->
    logMsg ("!! caught: " ++ unwords (take 1 (lines e))) >> return Nothing


---- CHAIN MARKERS
-- These two are recognized by value, not run: 'CheckProofs' matches
-- the annotation @Var@ itself (module @Tactic@, the given occurrence
-- name).

-- | End of a conversion chain. Not a proof: the checker stops pairing
-- chain lines at this annotation.
qed :: Tactic
qed = \ _ _ -> return Nothing

-- | Postulate the whole transition as an axiom.
postulate :: Tactic
postulate l r = return (Just (postThm l r))


---- STANDARD TACTICS

-- | Unfold a definition at the first difference between the lines.
-- The quoted name must be the function applied at that site.
-- Directional: the unfolded call sits on the current line; mirror
-- with 'reversed'.
def :: TH.Name -> Tactic
def nm = defOne (nameRef nm) 0

-- | Like 'def', but rewrite the @n@-th appearance (1-based) of the
-- quoted name instead of the first difference.
defRec :: TH.Name -> Integer -> Tactic
defRec nm = defOne (nameRef nm)

-- | Fire a previously proved lemma at the first difference between
-- the lines. The lemma's declaration must already be proved: its
-- theorem is registered as a rewrite rule.
prop :: TH.Name -> Tactic
prop nm = propOne (nameRef nm)

-- | Resolve a class-method call to its instance implementation at the
-- first difference between the lines.
inst :: TH.Name -> Tactic
inst nm = instOne (nameRef nm)

-- | Prove the transition by the trusted normalizer: both lines are
-- normalized and must reach the same expression.
beta :: Tactic
beta expr control = Just . symThm <$> kernelBeta control expr

-- | Eta-reduce at the first difference between the lines.
eta :: Tactic
eta = etaOne

-- | Use an induction hypothesis at the first difference between the
-- lines. Only available inside a case branch that the checker has
-- recognized as an induction over a declaration parameter; the
-- hypothesis whose left-hand side matches the difference is selected
-- automatically (innermost branch first).
rec :: Tactic
rec = recOne Nothing

-- | Like 'rec', but select the hypothesis of the recursive field
-- bound as the given name, e.g. @T.recNamed \"xs\"@.
recNamed :: String -> Tactic
recNamed = recOne . Just

recOne :: Maybe String -> Tactic
recOne mb_name expr control = withScope hdr $ do
  hyps <- currentHyps
  let visible = case mb_name of
        Nothing -> hyps
        Just nm -> filter ((== nm) . hypBinderName) hyps
  (diff_expr, ctx) <- firstDiff control expr
  case filter (\hyp -> alphaEq diff_expr (hypLhs hyp)) visible of
    hyp : _ -> Just <$> kernelStep expr (HypAt ctx diff_expr hyp) control
    []     -> throwError $
      "No induction hypothesis matches the rewrite site." ++
      maybe "" (\nm -> "\n  requested name: " ++ show nm) mb_name ++
      "\n  site: " ++ prettyExpr diff_expr ++
      "\n  available: " ++ availableNames hyps ++ "\n"
  where
    hdr = case mb_name of
      Nothing -> "rec"
      Just nm -> "recNamed " ++ show nm
    availableNames [] = "none"
    availableNames xs = intercalate ", " (map hypBinderName xs)

-- | Flip a direction-fixed tactic: prove @l ≡ r@ as the mirror of
-- what @t@ proves.
reversed :: Tactic -> Tactic
reversed t l r = fmap symThm <$> t r l

-- | Opt into both directions: try the tactic as given, then mirrored;
-- if neither proves anything, fall back to the original outcome.
tryBothWays :: Tactic -> Tactic
tryBothWays t l r = do
  res <- withScope "try as given"   (tryTactic (t l r))
  case res of
    Right (Just thm) -> return (Just thm)
    Right Nothing    -> mirrored (return Nothing)
    Left err         -> mirrored (throwError err)
  where
    mirrored fallback = do
      res <- withScope "try mirrored" (tryTactic (t r l))
      case res of
        Right (Just thm) -> return (Just (symThm thm))
        _                -> fallback
    tryTactic ma = (Right <$> ma) `catchError` (return . Left)

-- | TH quote to the checker's decoded-name form; plain quotes 'x
-- always carry the full package and module.
nameRef :: TH.Name -> NameRef
nameRef n = NameRef
  { nrOcc = TH.nameBase n, nrMod = TH.nameModule n, nrPkg = TH.namePackage n }


---- ONE-DIRECTIONAL WORKERS
-- Each selects the rewrite site ('firstDiff' / 'nAppearance'), checks
-- the site against the tactic's quoted name, and proposes a kernel
-- step; the kernel validates the rewrite itself and that the site
-- decomposes the rewritten line. Orientation: @expr@ is the current
-- line, @control@ the next one; the transition goes @expr ≡ control@.

defOne :: NameRef -> Integer -> Tactic
defOne comment n expr control = withScope ("def '" ++ nrOcc comment) $ do
  (diff_expr, ctx) <-
    if n <= 0
      then firstDiff control expr
      else nAppearance comment n expr
  let (func, args) = collectArgs diff_expr
  func_id <- checkComment comment func
  Just <$> kernelStep expr (DefAt ctx func_id args) control

propOne :: NameRef -> Tactic
propOne comment expr control = withScope ("prop '" ++ nrOcc comment) $ do
  (diff_expr, ctx) <- firstDiff control expr
  pstl             <- lookupPostl comment
  case collectArgs diff_expr of
    (Var _, _) -> return ()
    _          -> throwError "Not implemented: postl diff not var."
  Just <$> kernelStep expr (RuleAt ctx diff_expr pstl) control

-- | Fire a previously proved lemma /as a function equation/ at the
-- first difference between the lines. The kernel closes the lemma
-- over its value arguments (funext + eta), so the rewrite fires
-- where 'prop' cannot: at the bare function, e.g. under 'pure',
-- 'fmap' or an operator spine. Mirror with 'reversed'.
extProp :: TH.Name -> Tactic
extProp nm = extPropOne (nameRef nm)

extPropOne :: NameRef -> Tactic
extPropOne comment expr control = withScope ("extProp '" ++ nrOcc comment) $ do
  (diff_expr, ctx) <- firstDiff control expr
  pstl             <- lookupPostl comment
  case collectArgs diff_expr of
    (Var _, _) -> return ()
    _          -> throwError "Not implemented: postl diff not var."
  Just <$> kernelStep expr (ExtRuleAt ctx diff_expr pstl) control

-- | The registered postulate matching a quoted lemma name; the name
-- must resolve to exactly one.
lookupPostl :: NameRef -> KernelM PostlDef
lookupPostl comment = do
  postl_defs      <- gets st_postldefs
  let matchedPstls = filter (nameMatchesId comment . pstl_id) postl_defs
  case matchedPstls of
    [pstl] -> return pstl
    (_:_)  -> throwError $ "Unexpected postulate. Found more than one matched with comment `" ++ show comment ++ "`"
    []     -> throwError $ "Unexpected postulate. Not found match with comment `"             ++ show comment ++ "`"

instOne :: NameRef -> Tactic
instOne comment expr control = withScope ("inst '" ++ nrOcc comment) $ do
  (diff_expr, ctx) <- firstDiff control expr
  let (func, _) = collectArgs diff_expr
  _ <- checkComment comment func
  Just <$> kernelStep expr (InstAt ctx diff_expr) control

etaOne :: Tactic
etaOne expr control = withScope "eta" $ do
  (diff_expr, ctx) <- firstDiff control expr
  Just <$> kernelStep expr (EtaAt ctx diff_expr) control


---- SITE SELECTION (untrusted: the kernel verifies the proposed site)
-- | First difference between the two expressions: the differing
-- subexpression and the context it sits in;
-- @plugCtx ctx diff@ is always the inspected line.
firstDiff :: CoreExpr -> CoreExpr -> KernelM (CoreExpr, Ctx)
firstDiff contrl_expr expr =
  do
    (d_expr, ctx, _) <- go ([], []) contrl_expr expr
    logMsg $ "firstDiff result:" ++
      "\ncntr_expr:\n" ++ prettyExpr contrl_expr ++
      "\nexpr:\n" ++ prettyExpr d_expr ++ "\n"
    return (d_expr, ctx)

  where
    go cm_envs (Lam cntr_b cntr_body) (Lam b body) = do
      let new_cm_envs = bimap (cntr_b :) (b :) cm_envs
      res <- go new_cm_envs cntr_body body
      return $ updBuilder (CLam b) res
    -- casts are transparent for the diff: the site may sit under one
    -- (the context rebuilds it); the control side is never rebuilt
    go cm_envs ce (Cast e co) =
      go cm_envs ce e <&> (\(d, c, f) -> (d, CCast co c, f))
    go cm_envs (Cast ce _) e = go cm_envs ce e
    go cm_envs ce@(App _ (Type _)) e@(App _ (Type _)) = checkEq cm_envs ce e True
    go cm_envs (App cntr_f cntr_arg) (App f arg) =
      (go cm_envs cntr_f f <&>
        \case
          -- the diff extends up the application spine; the site is the
          -- whole spine, so the context resets with every extension
          (diff, _, True)    -> (App diff arg, Hole, True)
          (diff, ctx, False) -> (diff, CAppF ctx arg, False))
        <|> (go cm_envs cntr_arg arg <&> updBuilder (CAppA f))
    go cm_envs ce e@(App _ _) = checkEq cm_envs ce e True
    -- same shape: descend into the scrutinee first, then the
    -- alternatives left to right; a different shape is the diff itself
    go cm_envs ce@(Case cntr_s cntr_b _ cntr_alts) e@(Case s b ty alts)
      | altShapes cntr_alts == altShapes alts
      = (go cm_envs cntr_s s <&> wrapScrut) <|> goAlts [] cntr_alts alts
      | otherwise
      = checkEq cm_envs ce e False
      where
        wrapScrut (d, c, f) = (d, CCaseScrut b ty alts c, f)
        goAlts before (Alt _ cbs cbody : crest) (Alt con bs body : rest) =
          let case_envs  = bimap (cntr_b :) (b :) cm_envs
              alt_envs   = bimap (reverse cbs ++) (reverse bs ++) case_envs
              wrap (d, c, f) = (d, CCaseAlt s b ty before con bs rest c, f)
          in (go alt_envs cbody body <&> wrap)
               <|> goAlts (before ++ [Alt con bs body]) crest rest
        -- every alternative pair turned out equal: the whole case is
        goAlts _ _ _ = checkEq cm_envs ce e False
        altShapes = map (\(Alt con bs _) -> (con, length bs))
    go cm_envs ce e = checkEq cm_envs ce e False

    updBuilder updater (diff_expr, ctx, _) = (diff_expr, updater ctx, False)
    checkEq cm_envs ce e is_collect
      | alphaEqWithEnv cm_envs ce e = throwError $ "No difference." ++
        "\n  cntr_expr: " ++ prettyExpr ce ++
        "\n       expr: " ++ prettyExpr e ++ "\n"
      | otherwise    = do
        -- candidate diffs may later be discarded by '<|>' backtracking
        logMsg $ "Get diff:\n  cntr_expr: " ++ prettyExpr ce ++ "\n       expr: " ++ prettyExpr e ++ "\n"
        return (e, Hole, is_collect)

-- | The @n@-th (1-based) appearance of the quoted name in the
-- expression, as a rewrite site.
nAppearance :: NameRef -> Integer -> CoreExpr -> KernelM (CoreExpr, Ctx)
nAppearance comnt m expr = go m expr >>= (\(x, y, _) -> return (x, y))
  where
    go n (Lam b body) = go n body <&> updBuilder (CLam b)
    go n (Cast e co) = go n e <&> (\(x, y, m) -> (x, CCast co y, m))
    go n (App f arg) = do
      (new_e, new_ctx, new_n) <- go n f
      if new_n <= 0
        then return (new_e, CAppF new_ctx arg, new_n)
        else go n arg <&> updBuilder (CAppA f)
    go n (Case s b ty alts) = do
      (new_e, new_ctx, new_n) <- go n s
      if new_n <= 0
        then return (new_e, CCaseScrut b ty alts new_ctx, new_n)
        else goAlts [] alts
      where
        goAlts before (Alt con bs rhs : rest) = do
          (new_e, new_ctx, new_n) <- go n rhs
          if new_n <= 0
            then return (new_e, CCaseAlt s b ty before con bs rest new_ctx, new_n)
            else goAlts (before ++ [Alt con bs rhs]) rest
        goAlts before [] = return (Case s b ty before, Hole, n)
    go n f@(Var f_id) | nameMatchesId comnt f_id = return (f, Hole, n - 1)
    go n e = return (e, Hole, n)

    updBuilder updater (diff_expr, ctx, n) = (diff_expr, updater ctx, n)

-- | The function applied at the rewrite site must be the quoted name.
checkComment :: NameRef -> CoreExpr -> KernelM Id
checkComment comment (Var func_id)
  | nameMatchesId comment func_id = return func_id
  | otherwise                     = throwError $
      "Applied function_id does not match comment:" ++
      "\n Expected: " ++ show comment ++
      "\n Got     : " ++ prettyString func_id
checkComment _ e = throwError $ "Applied expression not a function call!\nGot: " ++ prettyString e
