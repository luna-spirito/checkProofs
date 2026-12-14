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

The standard tactics ('def', 'prop', 'extProp', 'law', 'extLaw', 'inst',
'eta', 'beta', 'defRec', 'rec') are ordinary 'Tactic' values built on
the trusted kernel API, exactly like the tactics a proof module defines
itself.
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
  , def, defRec, prop, extProp, law, extLaw, inst, beta, eta, reversed, tryBothWays
  , rec, recNamed
    -- * Site selection helpers
  , firstDiff, nAppearance
  ) where

import qualified Language.Haskell.TH.Syntax as TH
import GHC.Plugins hiding (getModule)
import Control.Monad (forM)
import Control.Monad.Except (MonadError(..))
import Control.Monad.State.Lazy (gets)
import Control.Applicative ((<|>))
import Data.Bifunctor (bimap)
import Data.Functor ((<&>))
import Data.List (inits, intercalate, tails, nubBy)
import Data.Function (on)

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

-- | Run a kernel computation and keep its error instead of throwing
-- it. The kernel's log keeps everything the computation wrote.
outcome :: KernelM a -> KernelM (Either String a)
outcome ma = (Right <$> ma) `catchError` (return . Left)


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
propOne = ruleTactic RuleAt "prop" lookupPostl

-- | Fire a previously proved lemma /as a function equation/ at the
-- first difference between the lines. The kernel closes the lemma
-- over its value arguments (funext + eta), so the rewrite fires
-- where 'prop' cannot: at the bare function, e.g. under 'pure',
-- 'fmap' or an operator spine. Mirror with 'reversed'.
extProp :: TH.Name -> Tactic
extProp nm = extPropOne (nameRef nm)

extPropOne :: NameRef -> Tactic
extPropOne = ruleTactic ExtRuleAt "extProp" lookupPostl

-- | Use a law of a type class, e.g. @T.law 'functorId@. The quoted
-- name is the class method stating the law. The law is that every
-- instance of the class proves it, and so it may be used where a
-- dictionary of the class is in scope (a constraint of the proof, or
-- of an instance being proved) and at an instance whose proof of it
-- was checked. Directional like 'prop': the law's left-hand side sits
-- on the current line; mirror with 'reversed'.
law :: TH.Name -> Tactic
law nm = lawTactic RuleAt "law" (nameRef nm)

-- | Like 'law', but as a function equation ('extProp' to 'prop'): a
-- law stated with its arguments also fires at the bare function.
extLaw :: TH.Name -> Tactic
extLaw nm = lawTactic ExtRuleAt "extLaw" (nameRef nm)

-- | One rule-firing worker: the site is the first difference, and the
-- rule @findRule@ finds for the quoted name must fire there.
ruleTactic :: (Ctx -> CoreExpr -> PostlDef -> Pf) -> String
           -> (NameRef -> KernelM PostlDef) -> NameRef -> Tactic
ruleTactic mk what findRule comment expr control =
  withScope (what ++ " '" ++ nrOcc comment) $ do
    (diff_expr, ctx) <- firstDiff control expr
    pstl             <- findRule comment
    case collectArgs diff_expr of
      (Var _, _) -> return ()
      _          -> throwError "Not implemented: postl diff not var."
    Just <$> kernelStep expr (mk ctx diff_expr pstl) control

-- | One law-firing worker: like 'ruleTactic' and, failing that, the
-- law where it applies. The two sides of a law are two ways of writing
-- one call, and their difference lies inside the arguments
-- (@fmap g (fmap h xs)@ against @fmap (g . h) xs@ differs in the outer
-- function), where the first difference is not the call the law is
-- about. So every whole application of the law's function in the
-- current line is tried too, outermost first, with every rule the law
-- goes by ('lookupLaw'); the kernel verifies each rewrite, that it
-- leads to the next line and that the law may be used there.
lawTactic :: (Ctx -> CoreExpr -> PostlDef -> Pf) -> String -> NameRef -> Tactic
lawTactic mk what comment expr control =
  withScope (what ++ " '" ++ nrOcc comment) $ do
    rules <- lookupLaw comment
    (diff_expr, ctx) <- firstDiff control expr
    let at_diff   = case collectArgs diff_expr of
          (Var _, _) -> [(diff_expr, ctx)]
          _          -> []
        elsewhere = nubBy (alphaEq `on` fst)
          [ candidate | pstl <- rules, candidate@(site, _) <- sitesOf (pstl_fid pstl) expr
                      , not (alphaEq site diff_expr) ]
        note = if null elsewhere
                 then ""
                 else "\nThe law was also tried at " ++ show (length elsewhere)
                      ++ " other positions of the current line.\n"
    case rules of
      []         -> throwError "Internal error. A law without a rule.\n"
      (pstl : _) -> case at_diff ++ elsewhere of
        -- the law's function is nowhere in the line: the usual error
        []    -> Just <$> kernelStep expr (mk ctx diff_expr pstl) control
        tries -> do
          attempts <- forM tries $ \ (site, ctx') ->
            mapM (\ rule -> outcome (kernelStep expr (mk ctx' site rule) control)) rules
          case [ thm | Right thm <- concat attempts ] of
            thm : _ -> return (Just thm)
            []      -> throwError $ case [ e | Left e <- concat attempts ] of
              (e : _) -> e ++ note
              []      -> "No rule fired." ++ note

-- | The registered postulate matching a quoted lemma name; the name
-- must resolve to exactly one. A law is not a lemma: it is assumed,
-- not proved, and has its own tactic.
lookupPostl :: NameRef -> KernelM PostlDef
lookupPostl comment = do
  postl_defs      <- gets st_postldefs
  let matchedPstls = filter (nameMatchesId comment . pstl_id) postl_defs
  case matchedPstls of
    [pstl] -> return pstl
    (_:_)  -> throwError $ "Unexpected postulate. Found more than one matched with comment `" ++ show comment ++ "`"
    []     -> do
      laws <- gets st_laws
      case filter (nameMatchesId comment . lawId) laws of
        (_:_) -> throwError $ "`" ++ show comment ++ "` is a law of a type class, not a proved lemma: use T.law."
        []    -> throwError $ "Unexpected postulate. Not found match with comment `"             ++ show comment ++ "`"

-- | The rules of the law matching a quoted method name; the name must
-- resolve to exactly one law ('Kernel.lawRules').
lookupLaw :: NameRef -> KernelM [PostlDef]
lookupLaw comment = do
  laws   <- gets st_laws
  lemmas <- gets st_postldefs
  let matchedLaws = filter (nameMatchesId comment . lawId) laws
  case matchedLaws of
    [lawDef] -> lawRules (lawId lawDef)
    (_:_) -> throwError $ "Unexpected law. Found more than one matched with comment `" ++ show comment ++ "`"
    []    -> case filter (nameMatchesId comment . pstl_id) lemmas of
      (_:_) -> throwError $ "`" ++ show comment ++ "` is a proved lemma, not a law of a type class: use T.prop."
      []    -> throwError $ "Unexpected law. Not found match with comment `" ++ show comment ++ "`"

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

-- | Every whole application of @f@ in the expression, outermost first,
-- with the context each sits in: @plugCtx ctx site@ is the expression.
-- The shorter spines an application is made of are not repeated.
sitesOf :: Id -> CoreExpr -> [(CoreExpr, Ctx)]
sitesOf f = go id False
  where
    headed e = case collectArgs e of (Var v, _) -> v == f; _ -> False
    -- @in_spine@: a strict part of an application of @f@ already yielded
    go outer in_spine e =
      [ (e, outer Hole) | not in_spine, App {} <- [e], headed e ]
        ++ case e of
             App fun arg ->
               go (outer . (`CAppF` arg)) (headed e) fun
                 ++ go (outer . CAppA fun) False arg
             Lam b body -> go (outer . CLam b) False body
             Cast e' co -> go (outer . CCast co) False e'
             Case s b ty alts ->
               go (outer . CCaseScrut b ty alts) False s
                 ++ concat [ go (outer . CCaseAlt s b ty before con bs after) False rhs
                           | (before, Alt con bs rhs, after) <- zip3 (inits alts) alts (drop 1 (tails alts)) ]
             _ -> []

-- | The function applied at the rewrite site must be the quoted name.
checkComment :: NameRef -> CoreExpr -> KernelM Id
checkComment comment (Var func_id)
  | nameMatchesId comment func_id = return func_id
  | otherwise                     = throwError $
      "Applied function_id does not match comment:" ++
      "\n Expected: " ++ show comment ++
      "\n Got     : " ++ prettyString func_id
checkComment _ e = throwError $ "Applied expression not a function call!\nGot: " ++ prettyString e
