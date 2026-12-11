{-# LANGUAGE FlexibleContexts #-}

{-|
Module      : Kernel
Description : Trusted core of the equational reasoning checker
License     : MIT

A minimal, isolated kernel: it depends only on GHC and general monad
libraries, never on the tactic layer. It provides:

* its own state ('KernelST': function tables, the postulate registry,
  the GHC session) and monad ('KernelM')
* 'Theorem': a proved equation. The type is abstract outside this
  module, and the only ways to obtain a theorem are the kernel API —
  'kernelStep' (one validated rewrite step), 'kernelBeta' (conversion
  by the trusted normalizer), 'postThm' (a postulated axiom),
  'casesThm' (exhaustive case analysis), 'indThm' (structural
  induction over such a case, nested cases included) and the compositors 'transThm', 'symThm'
  and 'congrThm'. A bug in the untrusted tactic layer ("CheckProofs")
  can only make a proof fail, never produce a false theorem.
* trusted rule services built on GHC's own rewriting machinery:
  definitional unfolding via @substExpr@, postulate rules via
  @lookupRule@, normalization via @simpleOptExpr@
* the postulate registry: every successfully proved declaration
  becomes a rewrite rule for later @Prop@ steps

Site selection (where to rewrite) lives in "CheckProofs" and is
untrusted: 'kernelStep' verifies that the proposed site decomposes the
rewritten line. Likewise 'PostlDef' values are abstract outside the
kernel, so only rules the kernel itself registered can fire.
-}
module Kernel
  ( -- * Kernel state and monad
    KernelST(..)
  , KernelM
  , logMsg
  , withScope
    -- * Judgments
  , Theorem
  , thmLeft
  , thmRight
    -- * Proposed steps
  , Pf(..)
    -- * Kernel API: the only theorem constructors
  , kernelStep
  , kernelBeta
  , postThm
  , transThm
  , symThm
  , congrThm
  , casesThm
    -- * Induction support
  , InductionPlan
  , ipVar
  , ipBranchIhs
  , ipNested
  , NestedCaseAny(..)
  , NestedCase
  , ncCase, ncLhs, ncRhs, ncBranchIhs
  , npHyp
  , Hyp
  , hypLhs
  , hypBinderName
  , indPlan
  , indThm
  , currentHyps
  , pushHyps
  , popHyps
    -- * Case-split support ('casesThm' and the branch extraction)
  , caseSplitLeaves
  , substVars
    -- * Site selection support (verified by 'kernelStep')
  , Ctx(..)
  , plugCtx
  , mapCtxExprs
  , alphaEq
  , alphaEqWithEnv
    -- * Rendering for logs and errors
  , prettyString
  , prettyExpr
    -- * Trusted services and registry
  , madePostulate
  , inlineLets
  , getStrById
  , PostlDef
  , pstl_id
  , FuncDef
  ) where

import GHC.Core
import GHC.Core.Map.Type (DeBruijn(..), deBruijnize, extendCME, extendCMEs
                         , emptyCME, CmEnv
                         , eqDeBruijnType, eqDeBruijnVar)
import GHC.Core.TyCo.Rep (Type(..), scaledThing)
import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.Predicate ( isDictTy )
import GHC.Plugins hiding (getModule, appPrec)

import Control.Monad.State.Lazy ( StateT, gets, modify )
import Control.Applicative ( (<|>) )
import Control.Monad ( when, unless, forM_ )
import Control.Monad.Except ( ExceptT, MonadError(..) )
import Data.List ( find, intercalate, unsnoc )
import Data.Maybe ( catMaybes, isJust )

import Log ( LogNode(..) )
import Data.Generics.Uniplate.Data (universe)

-- Simplifier
import GHC.Unit.External (initExternalUnitCache, eucEPS, ExternalPackageState(..))
import GHC.Driver.Config.Core.Opt.Simplify (initSimplifyExprOpts)
import GHC.Core.FamInstEnv (extendFamInstEnvList, emptyFamInstEnv)
import GHC.Core.Opt.Simplify (SimplifyExprOpts(..))
import GHC.Core.Opt.Simplify.Env ( getInScope, mkSimplEnv, setInScopeSet, seRuleOpts, SimplEnv (seMode) )
import GHC.Core.Opt.Simplify.Utils ( getUnfoldingInRuleMatch, activeRule )
import GHC.Core.SimpleOpt ( defaultSimpleOpts, simpleOptExpr )


---- KERNEL STATE
-- | A function definition represented by its identifier and Core body.
type FuncDef = (Id, CoreExpr)

-- | A postulate ready to fire as a rewrite rule. Abstract outside the
-- kernel: only 'madePostulate' creates these, so a forged rule cannot
-- reach 'kernelStep'.
data PostlDef = PostlDef {
  -- | Identifier of the postulate.
  pstl_id     :: Id,

  -- | Identifier of the head function appearing on the left-hand
  -- side of the rule.
  pstl_fid    :: Id,

  -- | The created Core rewrite rule.
  pstl_rule   :: CoreRule,

  -- | The sides the rule rewrites, kept so the kernel can
  -- re-abstract them ('funextClosedPstl').
  pstl_lhs    :: CoreExpr,
  pstl_rhs    :: CoreExpr
}

instance Outputable PostlDef where
  ppr p =
    text "PostlDef"
      $$ nest 2 (
           text "id:"   <+> ppr (pstl_id p)
        $$ text "fid:"  <+> ppr (pstl_fid p)
        $$ text "rule:" <+> ppr (pstl_rule p)
      )

-- | A hypothesis of a theorem's context: an assumed equation. Today
-- they come only from a verified plan ('indPlan', and 'npHyp' for the
-- nested cases of one) — @lhs[v := b] = rhs[v := b]@ for a recursive
-- field binder @b@ of an induction case — so a tactic cannot forge one.
data Hyp = Hyp {
  hyp_binder :: Id,
  hyp_lhs    :: CoreExpr,
  hyp_rhs    :: CoreExpr
}

-- | The hypothesis left-hand side, for tactics selecting a site.
hypLhs :: Hyp -> CoreExpr
hypLhs = hyp_lhs

-- | The source name of the binder the hypothesis is about, for
-- @T.recNamed@.
hypBinderName :: Hyp -> String
hypBinderName = getStrById . hyp_binder

-- | The same hypothesis: the same assumed equation.
sameHyp :: Hyp -> Hyp -> Bool
sameHyp a b = alphaEq (hyp_lhs a) (hyp_lhs b) && alphaEq (hyp_rhs a) (hyp_rhs b)

-- | Add a hypothesis to a context unless it is already there.
insertHyp :: Hyp -> [Hyp] -> [Hyp]
insertHyp h ctx = h : filter (not . sameHyp h) ctx

-- | The union of two contexts.
unionCtx :: [Hyp] -> [Hyp] -> [Hyp]
unionCtx = foldr insertHyp

-- | The union of a list of contexts.
unionsCtx :: [[Hyp]] -> [Hyp]
unionsCtx = foldr unionCtx []

-- | A nested case as the checker finds one in a proof: inside a
-- branch of an induction case, a case line splitting on one of the
-- branch's own binders, with the lines around it at its position. The
-- kernel verifies the shape ('indPlan') before it becomes part of a
-- plan as a 'NestedCase'.
data NestedCaseAny = NestedCaseAny {
  na_var  :: Id,           -- ^ the branch binder the case splits on
  na_case :: CoreExpr,     -- ^ the case expression
  na_lhs  :: CoreExpr,     -- ^ the lines around the case, at its position
  na_rhs  :: CoreExpr
}

-- | A verified nested case of an induction plan, created only by
-- 'indPlan'. The root branch that owns the binder may assume the
-- nested goal @nc_lhs = nc_rhs@ ('npHyp'); in exchange every branch
-- of the nested case proves that equation for its constructor
-- application.
data NestedCase = NestedCase {
  nc_var      :: Id,
  nc_case     :: CoreExpr,
  nc_lhs      :: CoreExpr,
  nc_rhs      :: CoreExpr,
  nc_branches :: [[Hyp]]
}

-- | A verified induction case: the split variable, the case tree, the
-- two local goal lines, per live branch the available induction
-- hypotheses and its nested cases. Created only by 'indPlan'.
data InductionPlan = InductionPlan {
  ip_var      :: Id,
  ip_case     :: CoreExpr,
  ip_lhs      :: CoreExpr,
  ip_rhs      :: CoreExpr,
  ip_branches :: [[Hyp]],
  ip_nested   :: [[NestedCase]]
}

-- | The variable the case splits on.
ipVar :: InductionPlan -> Id
ipVar = ip_var

-- | The per-branch induction hypotheses, in the same order as
-- 'caseSplitLeaves' (and so as the branch conversions).
ipBranchIhs :: InductionPlan -> [[Hyp]]
ipBranchIhs = ip_branches

-- | The nested cases of every root branch, in root branch order.
ipNested :: InductionPlan -> [[NestedCase]]
ipNested = ip_nested

-- | The hypothesis a root branch gets from a nested case: the nested
-- goal for the branch's binder.
npHyp :: NestedCase -> Hyp
npHyp nc = Hyp { hyp_binder = nc_var nc, hyp_lhs = nc_lhs nc, hyp_rhs = nc_rhs nc }

-- | The per-branch hypotheses of a nested case, in 'caseSplitLeaves'
-- order: per branch binder, the nested goal for a field of the nested
-- case's own type and the root goal for a field of the root type.
ncBranchIhs :: NestedCase -> [[Hyp]]
ncBranchIhs = nc_branches

-- | The case expression of a nested case.
ncCase :: NestedCase -> CoreExpr
ncCase = nc_case

-- | The goal lines of a nested case, at the position of its case.
ncLhs, ncRhs :: NestedCase -> CoreExpr
ncLhs = nc_lhs
ncRhs = nc_rhs

-- | The state the kernel runs in: function tables, the postulate
-- registry, the GHC session, the debug log (most recent first; the
-- caller splices it out), the stack of scopes opened by 'withScope'
-- and the stack of hypothesis frames.
data KernelST = KernelST {
  st_funcdefs  :: [FuncDef],
  st_base_defs :: [FuncDef],
  st_postldefs :: [PostlDef],
  st_hscenv    :: HscEnv,
  ks_log       :: [LogNode],
  ks_frames    :: [(String, [LogNode])],
  st_hyps      :: [[Hyp]]
}

-- | Kernel monad: errors, kernel state, IO for the GHC engines.
type KernelM = ExceptT String (StateT KernelST IO)

-- | Emit a log line into the kernel state.
logMsg :: String -> KernelM ()
logMsg msg = modify (\st -> st { ks_log = LogLine msg : ks_log st })

-- | Run an action as one scope of the log: everything it emits nests
-- under the header. Exception-safe: on an error the scope closes with
-- a @!!@ failure marker (the death site stays visible in the tree even
-- when an outer handler recovers), then the error is rethrown.
withScope :: String -> KernelM a -> KernelM a
withScope hdr act =
  do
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

-- | The hypotheses currently in scope, innermost branch first.
currentHyps :: KernelM [Hyp]
currentHyps = gets (concat . st_hyps)

-- | Enter one branch's hypothesis frame.
pushHyps :: [Hyp] -> KernelM ()
pushHyps hyps = modify (\st -> st { st_hyps = hyps : st_hyps st })

-- | Leave the innermost hypothesis frame.
popHyps :: KernelM ()
popHyps = do
  frames <- gets st_hyps
  case frames of
    []     -> throwError "Internal error. Hypothesis scope underflow."
    (_:fs) -> modify (\st -> st { st_hyps = fs })


---- RENDERING FOR LOGS AND ERRORS
-- | Like GHC's own display, but without unique suffixes on internal
-- names (the report style).
prettyString :: (Outputable a) => a -> String
prettyString = showSDocUnsafe . withPprStyle defaultUserStyle . ppr

-- | Occurrence name qualified by its defining module when it has one;
-- distinguishes same-named class methods of different modules.
nameWithMod :: Name -> String
nameWithMod n = maybe occ (\m -> moduleNameString (moduleName m) ++ "." ++ occ) (nameModule_maybe n)
  where occ = occNameString (nameOccName n)

-- $userexpr
-- Expressions rendered the way they are written in the source: type
-- applications, dictionary arguments and binders, casts and ticks are
-- omitted. This is the rendering of every log and error dump, so the
-- full desugared Core never has to be read.
--

-- | Application precedence; arguments of an application are rendered
-- atomically, so anything looser gets parenthesized.
appPrec :: Int
appPrec = 10

prettyExpr :: CoreExpr -> String
prettyExpr e = showsE 0 e ""

showsE :: Int -> CoreExpr -> ShowS
showsE p expr = case expr of
  Var v | isSymOcc (getOccName v)
          -> showParen True (showString (prettyString v))
        | otherwise
          -> showString (prettyString v)
  Lit l      -> showString (prettyString l)
  Cast e _   -> showsE p e
  Tick _ e   -> showsE p e
  Type _     -> showString "<type>"
  Coercion _ -> showString "<coercion>"
  App{} ->
    let (h, as) = collectApp expr
        ppH | atom h    = showsE 0 h
            | otherwise = showParen True (showsE 0 h)
    in  showParen (p > appPrec)
          (ppH . foldl (.) id [showChar ' ' . ppArg a | a <- as, visibleArg a])
  Lam{} | (bs, body) <- collectValLams expr
        , not (null bs) ->
    showParen (p > 0) $
      showString ("\\ " ++ unwords (map prettyString bs) ++ " -> ")
        . showsE 0 body
  Lam _ e -> showsE p e
  Let (NonRec b r) body ->
    showParen (p > 0) $
      showString ("let " ++ prettyString b ++ " = ")
        . showsE 0 r . showString " in " . showsE 0 body
  Let (Rec _) _ -> showString (prettyString expr)
  Case scrut _ _ alts ->
    showParen (p > 0) $
      showString ("case " ++ showsE 0 scrut "" ++ " of { ")
        . showString (intercalate "; " (map ppAlt alts))
        . showString " }"
    where
      ppAlt (Alt con bs rhs) =
        unwords (conStr con : [prettyString b | b <- bs, shownBinder b])
          ++ " -> " ++ showsE 0 rhs ""
      conStr DEFAULT = "_"
      conStr (LitAlt l) = prettyString l
      conStr (DataAlt dc)
        | isSymOcc (getOccName dc) = "(" ++ prettyString dc ++ ")"
        | otherwise                = prettyString dc
  where
    -- an argument is shown atomically only if it stays atomic once
    -- its invisible arguments are peeled off
    ppArg a
      | atomArg a = showsE 0 a
      | otherwise = showParen True (showsE 0 a)

-- | Split an application spine into head and arguments.
collectApp :: CoreExpr -> (CoreExpr, [CoreExpr])
collectApp (App f a) = (h, as ++ [a]) where (h, as) = collectApp f
collectApp e         = (e, [])

atom :: CoreExpr -> Bool
atom Var{} = True
atom Lit{} = True
atom _     = False

-- | Peel invisible arguments off an application spine: an expression
-- like @id \@a@ is atomic for the user, it reads as @id@.
stripSpineInvis :: CoreExpr -> CoreExpr
stripSpineInvis (App f a)
  | visibleArg a = App (stripSpineInvis f) a
  | otherwise    = stripSpineInvis f
stripSpineInvis e = e

-- | Is the argument atomic once its invisible arguments are peeled?
atomArg :: CoreExpr -> Bool
atomArg a = case stripSpineInvis a of
  Var{} -> True
  Lit{} -> True
  _     -> False

-- | Arguments invisible at the source level: type and coercion
-- applications ('isDictArg' dictionaries).
visibleArg :: CoreExpr -> Bool
visibleArg Type{}     = False
visibleArg Coercion{} = False
visibleArg a          = not (isDictArg a)

-- | Leading value-lambda binders and the body under them; type and
-- dictionary binders are skipped.
collectValLams :: CoreExpr -> ([Id], CoreExpr)
collectValLams (Lam b e)
  | shownBinder b = (b : bs, body) where (bs, body) = collectValLams e
collectValLams e = ([], e)

-- | Is the binder shown to the user? Type and dictionary binders are
-- implicit at the source level.
shownBinder :: Id -> Bool
shownBinder b = not (isTyVar b) && not (isDictId b)

isDictId :: Id -> Bool
isDictId v = isDictTy (idType v)

-- | Is the argument invisible at the source level? Either a
-- dictionary variable, or an application of a compiler-generated
-- evidence function (instances @$f…@, superclass selectors @$p1…@,
-- method defaults @$c…@).
isDictArg :: CoreExpr -> Bool
isDictArg (Var v) = isDictId v
isDictArg e = case headId e of
  Just v  -> isEvidenceOcc (occNameString (getOccName v))
  Nothing -> False
  where
    isEvidenceOcc occ = take 1 occ == "$" && length occ > 1

headId :: CoreExpr -> Maybe Id
headId (Var v)    = Just v
headId (App f _)  = headId f
headId (Cast e _) = headId e
headId _          = Nothing


---- EXPRESSION EQUALITY (trusted)
{-|
-- assume that any variable in convertion is OR
* in (\x ->) this convertion
* global func
* parametr for this function

-- alphaEq called for whole expr works correctly
-- for subexpr need to remember Lam-binds (\x ->)
-}
alphaEq :: CoreExpr -> CoreExpr -> Bool
alphaEq lhv rhv =
  deBruijnize l == deBruijnize r || eqZonkAny emptyCME emptyCME l r
  where
    l = eraseCasts lhv
    r = eraseCasts rhv

-- Called in getFirstDiff
alphaEqWithEnv :: ([Id], [Id]) -> CoreExpr -> CoreExpr -> Bool
alphaEqWithEnv (l_vars, r_vars) lhv rhv =
    deBrujinWithEnv l l_vars == deBrujinWithEnv r r_vars
    || eqZonkAny (extendCMEs emptyCME l_vars) (extendCMEs emptyCME r_vars) l r
  where
    l = eraseCasts lhv
    r = eraseCasts rhv
    deBrujinWithEnv :: CoreExpr -> [Id] -> DeBruijn CoreExpr
    deBrujinWithEnv e vars =
      case deBruijnize e of D cm_env a -> D (extendCMEs cm_env vars) a

-- | Alpha-equality with @ZonkAny@ as a wildcard, as a fallback after
-- the exact comparison failed.  GHC zonks metavariables no constraint
-- solved to @ZonkAny \@k n@; the number is a mere freshness token
-- (Note [Any types], wrinkle Any4, in "GHC.Builtin.Types") and the
-- term is parametric in the position, so terms differing only there
-- still denote the same value.  Pairs free of ZonkAny are delegated
-- back to the exact 'Eq' comparisons; acceptance requires at least
-- one wildcard consumed, so nothing outside ZonkAny positions is ever
-- identified.  Coercion payloads are compared exactly (a ZonkAny
-- there just fails), mirroring the exact comparison which ignores
-- 'Coercion' arguments and cast coercions wholesale.
eqZonkAny :: CmEnv -> CmEnv -> CoreExpr -> CoreExpr -> Bool
eqZonkAny env1 env2 e1 e2 = eq && used
  where (eq, used) = goE env1 env2 e1 e2

-- | (equal, consumed-a-wildcard); equality ANDs, wildcard-use ORs.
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

-- | Which subterms the parallel walk below must handle itself: those
-- where the exact comparisons actually look at types.  Binder types
-- matter under 'Lam' and recursive lets only; case and NonRec binder
-- types are never compared.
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

-- | Parallel structural walk over cast-erased expressions; mirrors
-- 'eqDeBruijnExpr' (GHC.Core.Map.Expr) clause by clause, extended
-- with the wildcard rule in 'goT'.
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
-- tickish payloads are annotations without semantics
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
      allW (zipWith (\(x, _) (y, _) -> goT env1 env2 (varType x) (varType y))
                    ps1 ps2)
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

-- | Parallel structural walk over types; mirrors 'eqDeBruijnType'
-- (GHC.Core.Map.Type) with the wildcard rule: a saturated
-- @ZonkAny \@k n@ on either side matches anything.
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

-- | Equality up to casts ('alphaEq'): casts are GHC's own definitional
-- equalities, so erasing them from a /copy/ can only identify terms
-- that are already equal; the compared terms themselves stay intact
-- and keep their types for the rule machinery.
eraseCasts :: CoreExpr -> CoreExpr
eraseCasts expr =
  case expr of
    Cast e _          -> eraseCasts e
    App f x           -> App (eraseCasts f) (eraseCasts x)
    Lam b e           -> Lam b (eraseCasts e)
    Let (NonRec b rhs) body -> Let (NonRec b (eraseCasts rhs)) (eraseCasts body)
    Let (Rec pairs) body ->
      Let (Rec [ (b, eraseCasts rhs) | (b, rhs) <- pairs ]) (eraseCasts body)
    Case s b ty alts  -> Case (eraseCasts s) b ty
                           [ Alt c bs (eraseCasts r) | Alt c bs r <- alts ]
    Tick _ e          -> eraseCasts e
    _                 -> expr


---- PROOF CONTEXTS
-- | An expression with a hole: where a rewrite applies.
-- @plugCtx ctx diff@ rebuilds the original expression.
data Ctx = Hole | CAppF Ctx CoreExpr | CAppA CoreExpr Ctx | CLam Id Ctx
  | CCast Coercion Ctx
    -- ^ the rewritten subterm sat under a cast
  | CCaseScrut Id Type [CoreAlt] Ctx
    -- ^ the rewritten subterm is (part of) the case scrutinee
  | CCaseAlt CoreExpr Id Type [CoreAlt] AltCon [Id] [CoreAlt] Ctx
    -- ^ the rewritten subterm is inside an alternative's right-hand
    -- side: @before@/@after@ are the untouched neighbouring alts

-- | Fill the hole of a context.
plugCtx :: Ctx -> CoreExpr -> CoreExpr
plugCtx Hole            e = e
plugCtx (CAppF ctx arg) e = App (plugCtx ctx e) arg
plugCtx (CAppA f ctx)   e = App f (plugCtx ctx e)
plugCtx (CLam b ctx)    e = Lam b (plugCtx ctx e)
plugCtx (CCast co ctx)  e = Cast (plugCtx ctx e) co
plugCtx (CCaseScrut b ty alts ctx) e = Case (plugCtx ctx e) b ty alts
plugCtx (CCaseAlt s b ty before con bs after ctx) e =
  Case s b ty (before ++ [Alt con bs (plugCtx ctx e)] ++ after)

-- | Rewrite every expression a context is made of (the untouched
-- arguments, scrutinees and alternatives around the hole); the hole
-- itself is not touched. Plugging commutes with it, so a split
-- position stays one when its lines are substituted.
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


---- PROOFS AND THEOREMS
-- | Justification for one local rewrite, proposed by a tactic
-- ("CheckProofs") and validated by 'kernelStep'. The context says
-- where the rewrite applies; the kernel checks that it decomposes the
-- rewritten line.
data Pf
  = DefAt Ctx Id [CoreExpr]
    -- ^ @plugCtx ctx (f args)@ equals the unfolding of @f@ at @args@
  | RuleAt Ctx CoreExpr PostlDef
    -- ^ @plugCtx ctx site@ equals the registered rule fired at @site@
  | InstAt Ctx CoreExpr
    -- ^ @plugCtx ctx site@ equals the class-method resolution at @site@
  | EtaAt Ctx CoreExpr
    -- ^ @plugCtx ctx site@ equals the eta-contraction of @site@
  | ExtRuleAt Ctx CoreExpr PostlDef
    -- ^ @plugCtx ctx site@ equals the /funext closure/ of the
    -- registered rule fired at @site@: from a pointwise rule
    -- @L v1 .. vn = R v1 .. vn@ the kernel derives @F = G@ between
    -- the eta-collapsed sides and rewrites @F@ to @G@ at @site@
  | HypAt Ctx CoreExpr Hyp
    -- ^ @plugCtx ctx site@ equals the in-scope hypothesis
    -- @site = rhs@ fired at @site@. The resulting theorem carries the
    -- hypothesis in its context, and only 'indThm' discharges it, in
    -- the branch that owns it.

-- | A judgement: an equation under a context of hypotheses,
-- @Γ ⊢ thmLeft ≡ thmRight@, the free variables universally quantified.
-- Abstract outside this module: every value is produced by the kernel
-- API, and the value's existence is the certificate — the API performs
-- the checks when it builds one. The theorem carries no proof term to
-- inspect or reconstruct. The context is empty for everything but
-- proofs made inside an induction branch: 'indThm' discharges a
-- branch's own hypotheses, and 'madePostulate' accepts only theorems
-- with an empty context.
data Theorem = Theorem
  { thmLeft  :: CoreExpr
  , thmRight :: CoreExpr
  , thmCtx   :: [Hyp]
  }

-- | Validate one chain transition: the step @pf@ rewrites a site of
-- @src@ and must reach something alpha-equal to @target@. The kernel
-- itself verifies that the site decomposes @src@, so a buggy tactic
-- cannot rewrite a term the proof never mentions.
kernelStep :: CoreExpr -> Pf -> CoreExpr -> KernelM Theorem
kernelStep src proposed target =
  do
    (lhs, rhs, ctx) <- checkStep proposed
    if not (alphaEq lhs src)
      then throwError $
        "Internal error. Kernel derivation does not start at the chain line." ++
        "\n line: " ++ prettyExpr src ++
        "\n  lhs: " ++ prettyExpr lhs ++ "\n"
      else do
        cmpCnvrs target rhs
        return Theorem { thmLeft = src, thmRight = target, thmCtx = ctx }

  where
    checkStep step = case step of
      DefAt ctx f_id args ->
        withScope ("DefAt " ++ prettyString f_id) $
        do
          (fl_id, func_body) <- getBodyByFuncId f_id
          logMsg $ "Substitute def for function: " ++ prettyString fl_id ++ "\n"
          let subst_func = easySubstFunc (Var fl_id) fl_id func_body
          simpl_expr <- simplifyOptFunc (plugCtx ctx (mkCoreApps subst_func args))
          return (plugCtx ctx (mkCoreApps (Var f_id) args), simpl_expr, [])

      RuleAt ctx site pstl ->
        withScope ("RuleAt " ++ prettyString (pstl_id pstl)) $
        do
          checkRegistered pstl
          lookup_expr <- substRule [pstl] site
          simpl_expr <- simplifyOptFunc (plugCtx ctx lookup_expr)
          return (plugCtx ctx site, simpl_expr, [])

      ExtRuleAt ctx site pstl ->
        withScope ("ExtRuleAt " ++ prettyString (pstl_id pstl)) $
        do
          checkRegistered pstl
          ext_pstl    <- funextClosedPstl pstl
          lookup_expr <- substRule [ext_pstl] site
          simpl_expr  <- simplifyOptFunc (plugCtx ctx lookup_expr)
          return (plugCtx ctx site, simpl_expr, [])

      InstAt ctx site ->
        withScope ("InstAt " ++ headFunc site) $
        do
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
        withScope ("HypAt " ++ hypBinderName hyp) $
        do
          inScope <- currentHyps
          real <- case find (sameHyp hyp) inScope of
            Just h  -> return h
            Nothing -> throwError $
              "Internal error. Hypothesis used outside its branch: " ++
              hypBinderName hyp ++ "\n"
          unless (alphaEq site (hyp_lhs real)) $
            throwError $
              "Induction hypothesis does not apply at the selected site." ++
              "\n hypothesis lhs: " ++ prettyExpr (hyp_lhs real) ++
              "\n          site: " ++ prettyExpr site ++ "\n"
          return (plugCtx ctx site, plugCtx ctx (hyp_rhs real), [real])

    -- Case-eta: the @f@ of @\\p -> case p of {…} ≡ f@, where every leaf
    -- of the (desugared pattern-lambda) case tree applies the same @f@
    -- to the scrutinee rebuilt from its path's pattern binders. Sound on
    -- well-typed Core: a case is exhaustive and along each path the
    -- rebuild is bound to the scrutinee by the match itself. Any default
    -- or literal leaf contributes a failing path, killing the conversion.
    caseEtaFn :: Var -> CoreExpr -> Maybe CoreExpr
    caseEtaFn p tree@(Case (Var q) _ _ alts)
      | p == q
      , Just fs@(f : rest) <- mapM leafFn (treePaths [] alts)
      , all (alphaEq f) rest
      , all noTreeBndrs fs
      = Just f
      where
        tree_bndrs = p : treeBndrs tree
        noTreeBndrs g = not (any (`elemVarSet` exprFreeVars g) tree_bndrs)

        -- every variable the case tree binds
        treeBndrs :: CoreExpr -> [Var]
        treeBndrs (Case _ b _ as) =
          b : concatMap (\(Alt _ bs r) -> bs ++ treeBndrs r) as
        treeBndrs _ = []

        -- root-to-leaf paths; a frame is (constructor, binders, the
        -- binder the next case matches on), the leaf alt ends the path
        treePaths frames (Alt (DataAlt dc) bs r : alts) = case r of
          Case (Var b) _ _ inner | b `elemVarSet` mkVarSet bs ->
            treePaths (frames ++ [(dc, bs, Just b)]) inner ++ treePaths frames alts
          _ -> (frames ++ [(dc, bs, Nothing)], r) : treePaths frames alts
        treePaths frames (Alt _ _ r : alts) = (frames, r) : treePaths frames alts
        treePaths _ [] = []

        leafFn (frames, body) = do
          let (fun, args) = collectArgs body
          (fargs, rebuild) <- unsnoc args
          case rebuilds frames rebuild of
            True  -> Just (mkCoreApps fun fargs)
            False -> Nothing

        -- does @e@ rebuild the scrutinee along the path? every frame's
        -- constructor applied to its binders; the continuing binder's
        -- slot holds the rest of the path, the others the bare binders
        rebuilds ((dc, bs, mb) : more) e =
          case collectArgs e of
            (Var v, cargs)
              | Just dc' <- isDataConId_maybe v, dc' == dc
              , targs <- filter (not . isTypeArg) cargs
              , length targs == length bs
              -> and (zipWith slot bs targs)
              where
                slot b arg | Just b == mb = rebuilds more arg
                           | otherwise    = alphaEq arg (Var b)
            _ -> False
        rebuilds _ _ = False
    caseEtaFn _ _ = Nothing

    -- the function applied at a rewrite site, for a scope header
    headFunc e = case collectArgs e of
      (Var f, _) -> prettyString f
      _          -> "?"

    -- Resolution of a class-method call to the instance implementation
    substituteInst expr =
      do
        (func_id, args) <- case collectArgs expr of
          (Var f_id, as) -> return (f_id, as)
          _              -> throwError $ "Applied expression not a function call!\nGot: " ++ prettyString expr
        func_body <- case maybeUnfoldingTemplate (idUnfolding func_id) of
          Just tmpl -> return tmpl
          Nothing   -> throwError $ "No unfolding template for " ++ prettyString func_id
        let subst_selector = mkCoreApps func_body (take 2 args)
        selector_simpl    <- simplifyOptFunc subst_selector
        logMsg $ "Substitute selector for instance_method: " ++ prettyString func_id ++ "\n"

        instce_id <- case collectArgs (args !! 1) of
          (Var instce_id, _) -> return instce_id
          _                  -> throwError $ "Not implemented: " ++ "instance_is not var."
        (inst_id, inst_body)  <- getBodyByFuncId instce_id
        let subst_inst         = easySubstFunc (localiseOcc inst_id selector_simpl)
                                               (localiseId inst_id) inst_body
        selector_inst         <- simplifyOptFunc subst_inst
        logMsg $ "Substitute instance for instance_method: " ++ prettyString instce_id ++ "\n"
        return $ mkCoreApps selector_inst (drop 2 args)

    ordinar_subst expr =
      do
        (fn_id, args) <- case collectArgsNoCast expr of
          (Var fn_id, args) -> return (fn_id, args)
          _                 -> throwError $ "Not implemented: function not var.\nGot: " ++ prettyString expr
        (func_id, func_body)        <- getBodyByFuncId fn_id
        let subst_func = easySubstFunc (Var fn_id) func_id func_body
        logMsg $ "Substitute instance method for inst: " ++ prettyString func_id ++ "\n"
        return $ mkCoreApps subst_func args

-- | 'collectArgs' treating casts as transparent: instance methods come
-- wrapped in class-axiom coercions (@N:Functor@ etc.) inside the
-- application spine. The dropped head coercions are definitional and
-- every later comparison is cast-insensitive ('alphaEq').
collectArgsNoCast :: CoreExpr -> (CoreExpr, [CoreExpr])
collectArgsNoCast = go []
  where
    go acc (App f arg) = go (arg : acc) f
    go acc (Cast e _)  = go acc e
    go acc e           = (e, acc)

-- | Prove two whole lines convertible by the trusted normalizer.
kernelBeta :: CoreExpr -> CoreExpr -> KernelM Theorem
kernelBeta ctl e =
  do
    n_ctl <- simplifyOptFunc ctl
    n_e   <- simplifyOptFunc e
    cmpCnvrs n_ctl n_e
    return Theorem { thmLeft = ctl, thmRight = e, thmCtx = [] }

-- | A postulated equation: assumed, not derived.
postThm :: CoreExpr -> CoreExpr -> Theorem
postThm l r = Theorem { thmLeft = l, thmRight = r, thmCtx = [] }

-- | Transitivity: @a ≡ b@ and @b ≡ c@ prove @a ≡ c@; the middle
-- terms must agree and the contexts of both theorems are united.
transThm :: Theorem -> Theorem -> KernelM Theorem
transThm tl tr
  | alphaEq (thmRight tl) (thmLeft tr) =
      return Theorem { thmLeft = thmLeft tl, thmRight = thmRight tr
                     , thmCtx = unionCtx (thmCtx tl) (thmCtx tr) }
  | otherwise = throwError $
      "Internal error. Transitivity on non-matching middle terms." ++
      "\n  " ++ prettyString (thmRight tl) ++
      "\n  " ++ prettyString (thmLeft tr) ++ "\n"

-- | Symmetry of equality.
symThm :: Theorem -> Theorem
symThm thm = Theorem { thmLeft = thmRight thm, thmRight = thmLeft thm
                     , thmCtx = thmCtx thm }

-- | Congruence: a theorem @l ≡ r@ holds at any position of a line,
-- @C[l] ≡ C[r]@. Like the context of a 'Pf' step, @ctx@ comes from
-- the untrusted checker, and plugging is the only operation here, so
-- the result is about nothing but the theorem's two sides.
congrThm :: Ctx -> Theorem -> Theorem
congrThm Hole thm = thm
congrThm ctx thm =
  Theorem { thmLeft = plugCtx ctx (thmLeft thm)
          , thmRight = plugCtx ctx (thmRight thm)
          , thmCtx = thmCtx thm }

---- CASE SPLIT
-- | Capture-avoiding substitution of variables. The case-split
-- machinery uses it on both sides: the branch-chain extraction in
-- "CheckProofs" substitutes the tree-path commitments into the branch
-- lines, and 'casesThm' computes the expected endpoints with the very
-- same function, so the two cannot disagree.
substVars :: [(Var, CoreExpr)] -> CoreExpr -> CoreExpr
substVars sub e = substExpr subst e
  where
    frees = foldr (unionVarSet . exprFreeVars) (exprFreeVars e) (map snd sub)
    scope = mkInScopeSet (frees `unionVarSet` mkVarSet (map fst sub))
    subst = mkOpenSubst scope sub

-- | Live leaves of a case-split tree: for each one, the commitments
-- its tree path makes about the split's variables and the leaf body
-- (the branch chain as written). A path commits a variable when a
-- case refines it to a constructor (a default alternative commits to
-- the one remaining constructor, if that has no fields); a path whose
-- alternative is contradicted by the commitments so far is dead and
-- contributes no leaf; a path that evaluates to bottom (@case … of
-- {}@) is vacuous. The compilation may break the tree up by join
-- points: a jump to (or a saturated application of) a known join
-- continues the walk in the join's body with the jump site's
-- commitments, so the branches of the join unreachable from this
-- site die here.
--
-- Every node's alternatives must cover its type's constructors (or
-- have a default), so for every value of the split's variables some
-- leaf — a proof or a bottom — is reached; this is what makes
-- 'casesThm' sound.
caseSplitLeaves :: [(Var, CoreExpr)] -> CoreExpr
                -> Either String [([(Var, CoreExpr)], CoreExpr)]
caseSplitLeaves js expr =
  do
    (js', tree) <- stripJoins js expr
    leaves      <- node js' [] (exprFreeIdsList tree) tree
    Right (dedupe leaves)
  where
    -- leading non-recursive let-bindings: join points of the case
    -- compilation, the tree's jumps refer to them
    stripJoins acc (Let (NonRec j rhs) body) = stripJoins ((j, rhs) : acc) body
    stripJoins _ (Let (Rec _) _) = Left "case split: recursive let in a case line"
    stripJoins acc body = Right (acc, body)

    -- one node of the walk: @body@ runs under the commitments @rho@
    node js rho cand body = case body of
      Let (NonRec j rhs) b -> node ((j, rhs) : js) rho cand b
      Let (Rec _) _        -> Left "case split: recursive let in the case tree"
      Case _ _ _ []        -> Right []   -- @case e of {}: bottom, vacuous
      _ | (Var j, jargs) <- collectArgsNoCast body
        -- a jump into a join point: walk the join's body with its
        -- binders mapped to the jump site's arguments and the jump
        -- site's commitments (a branch of the join unreachable from
        -- this site dies on the commitments here)
        , Just jrhs <- assoc j js ->
          let (jbs, jbody) = leadingLams [] jrhs
          in if length jbs == length jargs
               then node js rho cand (substVars (zip jbs jargs) jbody)
               else Left "case split: jump with the wrong number of arguments"
        -- an inlined join point: the same walk by beta-reduction
        | (lf, largs) <- collectArgsNoCast body
        , (lbs, lbody) <- leadingLams [] lf
        , not (null lbs), length lbs == length largs ->
          node js rho cand (substVars (zip lbs largs) lbody)
      Case (Var v) _ _ node_alts
        | Just w <- assoc v rho -> refine js rho cand w node_alts
        | v `elem` cand         -> refine js ((v, Var v) : rho) cand (Var v) node_alts
        | otherwise -> Left ("case split: case on a binder not determined by the split:\n"
                             ++ prettyExpr body)
      Case scrut _ _ node_alts
        | (Var f, _) <- collectArgs scrut, isJust (isDataConId_maybe f) ->
            refine js rho cand scrut node_alts
        | otherwise -> Left ("case split: unsupported scrutinee:\n" ++ prettyExpr scrut)
      _ -> Right [(commit rho cand, body)]

    leadingLams acc (Lam b e) = leadingLams (b : acc) e
    leadingLams acc e = (reverse acc, e)

    -- the alternatives refining the determined form @w@: at a known
    -- constructor only the matching alternative (or the default) is
    -- live; the rest of the tree is dead there
    refine js rho cand w alts =
      do
        cover w alts
        let live = case conForm w of
              Just (Right (f, _)) ->
                let matches (Alt (DataAlt c) _ _) = isDataConId_maybe f == Just c
                    matches _ = False
                in case find matches alts of
                     Just a  -> [a]
                     Nothing -> filter isDefaultAlt alts
              _ -> alts
        when (null live) $ throwError
          "case split: no alternative matches the scrutinee of the case"
        concat <$> mapM (alt js rho cand w alts) live

    -- per-node coverage: a default alternative covers the rest; a
    -- variable node must match every constructor of its type, a
    -- constructor-scrutinee node is decided already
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
            where matches (Alt (DataAlt c') _ _) = dataConWorkId c' == dataConWorkId c
                  matches _ = False
      _ -> Right ()

    alt js rho cand w alts (Alt DEFAULT [] body) =
      maybe (node js rho cand body)
            (\(u, cu) -> node js (extend rho u cu) cand body)
            (defCommit w alts)
    alt _ _ _ _ _ (Alt (LitAlt _) _ _) = Left "case split: literal alternative"
    alt js rho cand w _ (Alt (DataAlt c) bs body) = case conForm w of
      Just (Left u) ->
        -- commitment: the refined variable is this constructor
        -- applied to the alternative's binders
        conInst u c bs >>= \cu ->
          node js (extend rho u cu ++ map (\b -> (b, Var b)) bs) cand body
      Just (Right (f, args))
        | isDataConId_maybe f == Just c ->
            let targs = filter (not . isTypeArg) args
            in if length targs == length bs
                 then node js (extends rho (zip bs targs)) cand body
                 else Left "case split: constructor application does not match its alternative"
        | otherwise -> Right []   -- dead path
      Nothing -> Left ("case split: case on an undetermined term:\n" ++ prettyExpr w)

    -- what a default alternative pins its variable to: the one
    -- constructor no written alternative matches, when there is
    -- exactly one and it has no fields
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

    -- the committed form of @u@: its type's constructor applied to
    -- the alternative's binders
    conInst u c bs = case splitTyConApp_maybe (idType u) of
      Just (tc, tys) | tc == dataConTyCon c ->
        Right (mkCoreApps (Var (dataConWrapId c)) (map Type tys ++ map Var bs))
      _ -> Left ("case split: " ++ prettyString (dataConWrapId c)
                 ++ " does not refine " ++ prettyString u)

    -- @Left u@: a variable; @Right (f, args)@: a saturated
    -- constructor application
    conForm :: CoreExpr -> Maybe (Either Var (Id, [CoreExpr]))
    conForm (Var v) = Just (Left v)
    conForm e | (Var f, args) <- collectArgs e
              , isJust (isDataConId_maybe f) = Just (Right (f, args))
    conForm _ = Nothing

    extend rho u w = (u, w) : filter ((/= u) . fst) rho
    extends rho subs = foldl (\r (u, w) -> extend r u w) rho subs

    -- the split's commitments so far: every candidate refined away
    -- from itself
    commit rho cand = [(v, w) | v <- cand, Just w <- [assoc v rho], not (isSelf v w)]
    isSelf v (Var u) = u == v
    isSelf _ _ = False

    assoc v xs = case find ((== v) . fst) xs of
      Just (_, w) -> Just w
      Nothing     -> Nothing

    -- jump sites can reach the same leaf through several paths; one
    -- leaf per distinct (commitments, body) pair
    dedupe = foldr keep []
    keep l@(s, b) acc
      | any (sameLeaf l) acc = acc
      | otherwise = l : acc
    sameLeaf (s1, b1) (s2, b2) =
      alphaEq b1 b2 && length s1 == length s2 &&
      all (\(v, w) -> any (\(v', w') -> v == v' && alphaEq w w') s2) s1

-- | Case-split theorem: @lhs ≡ rhs@ because the case expression
-- splits exhaustively over its variables and every live leaf proves
-- the substitution instance of the two outer lines ('substVars'
-- computes the instances). Exhaustivity is checked node by node
-- during the walk in 'caseSplitLeaves': every node's alternatives
-- must cover the node's type or have a default, so for every value of
-- the split's variables some leaf — a branch theorem or a bottom
-- path — discharges the obligation. The branch theorems are in
-- live-leaf order, as returned by 'caseSplitLeaves'; @js@ are the
-- join points the case line's tree may jump to.
casesThm :: [(Var, CoreExpr)] -> CoreExpr -> CoreExpr -> CoreExpr
         -> [Theorem] -> KernelM Theorem
casesThm js case_expr lhs rhs branch_thms =
  do
    leaves <- either throwError pure (caseSplitLeaves js case_expr)
    when (length leaves /= length branch_thms) $ throwError $
      "Case split: the tree has " ++ show (length leaves) ++
      " live leaves, but " ++ show (length branch_thms) ++ " branch proofs."
    mapM_ (uncurry leafCheck) (zip leaves branch_thms)
    return Theorem { thmLeft = lhs, thmRight = rhs
                   , thmCtx = unionsCtx (map thmCtx branch_thms) }
  where
    leafCheck (sub, _) thm =
      let l' = substVars sub lhs
          r' = substVars sub rhs
      in unless (alphaEq (thmLeft thm) l' && alphaEq (thmRight thm) r') $
           throwError $
             "Case-split branch proves other endpoints." ++
             "\n  expected: " ++ prettyExpr l' ++ "\n       ==: " ++ prettyExpr r' ++
             "\n  proved:   " ++ prettyExpr (thmLeft thm) ++ "\n       ==: " ++ prettyExpr (thmRight thm)

---- INDUCTION
-- | Build a verified induction plan for a case line, if the case has
-- the supported shape. The plan records, per live branch, the
-- hypotheses @lhs[v := b] = rhs[v := b]@ for the recursive field
-- binders @b@, and the nested cases: those of the @proposals@ that
-- split on a binder of a branch and have the supported shape too (a
-- proposal of any other shape is left out and gives no hypothesis).
-- Nothing is installed here: the checker scopes the hypotheses around
-- each branch.
--
-- The accepted shape is deliberately narrow: one @case@ on a free
-- variable, every constructor explicitly (no default/literal
-- alternatives), exactly one leaf per alternative (no nested pattern
-- matches), a plain @data@ type, and a recursive occurrence only as a
-- whole field @D args@ (a direct field: its binder gets a hypothesis)
-- or as one whole argument of another type constructor application in
-- a field (a nested field, e.g. @[D args]@: its binder gets a
-- hypothesis through a nested case only).
--
-- A nested case follows the recursor of a nested data type such as
-- @data Rose a = Rose a [Rose a]@. The root goal @P@ is proved by
-- structural induction, so it may be assumed for every root-type
-- value inside the root value. The root branch may assume the nested
-- goal @Q w@ for its field @w@; in exchange, the branches of the
-- nested case prove @Q@ for every constructor application of the
-- nested type, by an induction of their own: from @P@ on the
-- root-type fields of the application and @Q@ on the fields of the
-- nested type.
indPlan :: [NestedCaseAny] -> CoreExpr -> CoreExpr -> CoreExpr -> KernelM (Maybe InductionPlan)
indPlan proposals case_expr lhs rhs =
  withScope "indPlan" $
  case case_expr of
    Case (Var v) _ _ alts -> do
      let goalHasV = v `elemVarSet` exprFreeVars lhs
                     || v `elemVarSet` exprFreeVars rhs
      if not goalHasV
        then disable "the split variable does not occur in the goal"
        else case splitTyConApp_maybe (idType v) of
          Nothing -> disable "the split variable is not of a data type"
          Just (tc, _) -> case shapeError tc alts of
            Just why -> disable why
            Nothing
              | not (positiveData tc) ->
                  disable "the data type has a recursive occurrence that is neither a direct nor a nested field"
              | otherwise -> do
                  mleaves <- case caseSplitLeaves [] case_expr of
                    Left e       -> disable ("case split: " ++ e)
                    Right leaves -> return (Just leaves)
                  case mleaves of
                    Nothing -> return Nothing
                    Just leaves
                      | length leaves /= length alts ->
                          disable "the case has nested pattern matches"
                      | not (all (onlySplitVar v) leaves) ->
                          disable "the case refines a nested pattern"
                      | otherwise -> do
                          let branch_ihs = map (branchFor v lhs rhs) alts
                          branch_nested <- mapM (\alt -> catMaybes <$> mapM (nestedCase v alt) proposals) alts
                          if all null branch_ihs && all null branch_nested
                            then disable "the case has no direct recursive fields and no nested case"
                            else do
                              logMsg $ "Induction plan on `" ++ prettyString v ++
                                "` with " ++ show (length alts) ++ " branches, " ++
                                show (length (concat branch_ihs)) ++ " hypotheses and " ++
                                show (length (concat branch_nested)) ++ " nested cases.\n"
                              return $ Just InductionPlan
                                { ip_var      = v
                                , ip_case     = case_expr
                                , ip_lhs      = lhs
                                , ip_rhs      = rhs
                                , ip_branches = branch_ihs
                                , ip_nested   = branch_nested
                                }
    _ -> disable "the line is not a single case on a variable"
  where
    disable why = do
      logMsg $ "Induction not available: " ++ why ++ ".\n"
      return Nothing

    -- the first condition of the supported shape that a case on a
    -- plain data type fails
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

    -- A simple split refines only the split variable. Refining any
    -- other binder means the desugaring contains a nested pattern
    -- match (e.g. @x:y:zs@), which is outside the supported shape.
    onlySplitVar v (sub, _) = all ((== v) . fst) sub

    simpleAlt tc (Alt (DataAlt dc) bs _) =
      dataConTyCon dc == tc && length bs == dataConRepArity dc
    simpleAlt _ _ = False

    -- A plain alternative's body is the branch chain. If it starts
    -- (after the compiler's join lets) with another case, the source
    -- pattern was nested, e.g. @x:y:zs@.
    altBodyFlat (Alt _ _ body) = noNestedCase body
    altBodyFlat _ = False
    noNestedCase (Let (NonRec _ _) body) = noNestedCase body
    noNestedCase Case{} = False
    noNestedCase _ = True

    covers tc alts =
      let cons    = [dc | Alt (DataAlt dc) _ _ <- alts]
          allCons = tyConDataCons tc
      in length cons == length allCons
         && all (\c -> length (filter (== c) cons) == 1) allCons

    -- per branch binder of the root case, the root goal for the binder
    branchFor v l r (Alt _ bs _) = concat [ goal b v l r | b <- bs ]

    -- a proposed nested case on one of the alternative's binders, if
    -- it has the supported shape
    nestedCase v (Alt _ bs _) (NestedCaseAny w ncase nlhs nrhs)
      | w `notElem` bs = return Nothing
      | otherwise = withScope ("nested case on `" ++ prettyString w ++ "`") $
          case ncase of
            Case (Var w') _ _ nalts | w' == w ->
              case splitTyConApp_maybe (idType w) of
                Nothing -> unused "the split variable is not of a data type"
                Just (tc, _) -> case shapeError tc nalts of
                  Just why -> unused why
                  Nothing -> do
                    mleaves <- case caseSplitLeaves [] ncase of
                      Left e       -> unused ("case split: " ++ e)
                      Right leaves -> return (Just leaves)
                    case mleaves of
                      Nothing -> return Nothing
                      Just leaves
                        | length leaves /= length nalts ->
                            unused "the case has nested pattern matches"
                        | not (all (onlySplitVar w) leaves) ->
                            unused "the case refines a nested pattern"
                        | otherwise ->
                            let branch_ihs = map (nestedBranchFor v w nlhs nrhs) nalts
                            in do
                              logMsg $ "Nested case on `" ++ prettyString w ++
                                "` with " ++ show (length nalts) ++ " branches and " ++
                                show (length (concat branch_ihs)) ++ " hypotheses.\n"
                              return $ Just NestedCase
                                { nc_var      = w
                                , nc_case     = ncase
                                , nc_lhs      = nlhs
                                , nc_rhs      = nrhs
                                , nc_branches = branch_ihs }
            _ -> unused "the case is not a single case on the binder of its branch"
      where
        unused why = do
          logMsg $ "Nested case not available: " ++ why ++ ".\n"
          return Nothing

    -- per branch binder @b@ of a nested case on @w@: the nested goal
    -- for @b@ if @b@ has the nested type, the root goal for @b@ if it
    -- has the root type
    nestedBranchFor v w nlhs nrhs (Alt _ bs _) =
      concat [ goal b w nlhs nrhs ++ goal b v lhs rhs | b <- bs ]

    -- the goal @l = r@ for the binder @b@, if @b@ has the type of the
    -- goal's variable @u@
    goal b u l r
      | eqType (idType b) (idType u) =
          [ Hyp { hyp_binder = b
                , hyp_lhs    = substVars [(u, Var b)] l
                , hyp_rhs    = substVars [(u, Var b)] r } ]
      | otherwise = []

    positiveData tc =
      let tys = mkTyVarTys (tyConTyVars tc)
      in all (all (positiveField tc) . fieldTys tys) (tyConDataCons tc)

    fieldTys tys dc = map scaledThing (dataConInstArgTys dc tys)

    viewTy ty = maybe ty id (coreView ty)

    -- A recursive occurrence is allowed only as a whole: the field
    -- type @D args@ itself (a direct field), or one whole argument of
    -- another type constructor application, e.g. @[D args]@ (a nested
    -- field). Any other occurrence of @D@ in a field is rejected.
    positiveField tc ty =
      case viewTy ty of
        TyConApp tc' tys
          | tc' == tc  -> not (any (occursTyCon tc) tys)
          | otherwise  -> all (wholeArg tc) tys
        _ -> not (occursTyCon tc ty)

    wholeArg tc a =
      not (occursTyCon tc a) ||
      case viewTy a of
        TyConApp tc' tys -> tc' == tc && not (any (occursTyCon tc) tys)
        _                -> False

    occursTyCon tc ty =
      case viewTy ty of
        TyVarTy _              -> False
        AppTy f a              -> occursTyCon tc f || occursTyCon tc a
        TyConApp tc' tys       -> tc' == tc || any (occursTyCon tc) tys
        ForAllTy _ t           -> occursTyCon tc t
        FunTy _ _ a b          -> occursTyCon tc a || occursTyCon tc b
        CastTy t _             -> occursTyCon tc t
        CoercionTy _           -> False
        LitTy _                -> False

-- | Discharge the hypotheses of one verified case, nested cases
-- included. The branch theorems must prove the substituted goal lines
-- (checked by 'casesThm'), and the context of each branch must consist
-- of the hypotheses it is given plus the hypotheses already in scope
-- from enclosing inductions. A root branch is given its own
-- hypotheses and the nested goal of each of its nested cases; the
-- branches of a nested case, which prove those goals, are given the
-- hypotheses for their own fields only. The conclusion keeps the
-- enclosing hypotheses and drops only this plan's.
indThm :: InductionPlan -> [Theorem] -> [[Theorem]] -> KernelM Theorem
indThm plan branch_thms nested_thmss =
  withScope "indThm" $
    do
      let branches = ip_branches plan
          nested   = concat (ip_nested plan)
          own      = concat branches ++ concat (concatMap nc_branches nested) ++ map npHyp nested
      in_scope <- currentHyps
      let outer = filter (\h -> not (any (sameHyp h) own)) in_scope
          available ihs h = any (sameHyp h) ihs || any (sameHyp h) outer
          checkCtx what ihs thm =
            let stray = filter (not . available ihs) (thmCtx thm)
            in unless (null stray) $
                 throwError $
                   "Induction " ++ what ++ " used a hypothesis that is not available in it." ++
                   concat ["\n  " ++ prettyExpr (hyp_lhs h) ++ " = " ++ prettyExpr (hyp_rhs h) | h <- stray] ++ "\n"
      when (length branch_thms /= length branches) $
        throwError $
          "Induction: the plan has " ++ show (length branches) ++
          " branches, but " ++ show (length branch_thms) ++ " branch proofs were given."
      when (length nested_thmss /= length nested) $
        throwError $
          "Induction: the plan has " ++ show (length nested) ++
          " nested cases, but " ++ show (length nested_thmss) ++ " nested proofs were given."
      forM_ (zip3 [1 :: Int ..] nested nested_thmss) $ \(k, nc, thms) -> do
        when (length thms /= length (nc_branches nc)) $
          throwError $
            "Induction: nested case " ++ show k ++ " has " ++ show (length (nc_branches nc)) ++
            " branches, but " ++ show (length thms) ++ " branch proofs were given."
        forM_ (zip (nc_branches nc) thms) $ \(ihs, thm) ->
          checkCtx ("branch of nested case " ++ show k) ihs thm
        _ <- casesThm [] (nc_case nc) (nc_lhs nc) (nc_rhs nc) thms
        return ()
      forM_ (zip3 [1 :: Int ..] branches branch_thms) $ \(i, ihs, thm) ->
        checkCtx ("branch " ++ show i) (ihs ++ map npHyp (ip_nested plan !! (i - 1))) thm
      thm <- casesThm [] (ip_case plan) (ip_lhs plan) (ip_rhs plan) branch_thms
      return thm { thmCtx = filter (\h -> not (any (sameHyp h) own)) (thmCtx thm) }

-- | Guard for 'RuleAt': the fired rule must come from the registry.
checkRegistered :: PostlDef -> KernelM ()
checkRegistered pstl = do
  postl_defs <- gets st_postldefs
  case any (\p -> pstl_id p == pstl_id pstl) postl_defs of
    True  -> return ()
    False -> throwError $
      "Internal error. Firing a rule that is not in the registry: " ++ prettyString (pstl_id pstl)


---- TRUSTED RULE SERVICES
getStrById :: Id -> String
getStrById v = occNameString (getOccName v)

getBodyByFuncId :: Id -> KernelM (Id, CoreExpr)
getBodyByFuncId func_id =
  do
    let (fl_id, stDefs) = case nameModule_maybe (idName func_id) of
          Just modl | showSDocUnsafe (ppr modl) == "ProofBase" -> (localiseId func_id, st_base_defs)
          _                                                    -> (localiseId func_id, st_funcdefs)
    func_defs <- gets stDefs
    case lookup func_id func_defs of
      Just func_body -> return (fl_id, func_body)
      Nothing        ->
        case unfoldingBody func_id of
          Just func_body -> return (fl_id, localiseOcc func_id func_body)
          Nothing        -> throwError $ "Function definition not found for:\n" ++ prettyString func_id

-- | Body of an external definition, taken from its interface
-- unfolding. @realIdUnfolding@ sees through loop breakers, which
-- @idUnfolding@ hides. The checker session must read unfoldings
-- (@-fno-ignore-interface-pragmas@), and the defining package must
-- expose them (@-fexpose-all-unfoldings@ for recursive definitions).
unfoldingBody :: Id -> Maybe CoreExpr
unfoldingBody func_id =
  maybeUnfoldingTemplate (idUnfolding func_id)
    <|> maybeUnfoldingTemplate (realIdUnfolding func_id)

-- | substExpr wrapper
easySubstFunc :: CoreExpr -> Id -> CoreExpr -> CoreExpr
easySubstFunc expr fn_id fn_body = substExpr subst expr
  where
  delFunFV = mkInScopeSet $ delVarSet (exprFreeVars expr) fn_id
  subst = extendSubst (mkEmptySubst delFunFV) fn_id fn_body

-- | 'substExpr' rewrites only local ids at their occurrences
-- ('lookupIdSubst' returns global ids untouched), so an id loaded from
-- another module's binds must be localised before its body is inlined.
localiseOcc :: Id -> CoreExpr -> CoreExpr
localiseOcc fn_id = go
  where
  uq = getUnique fn_id
  go (Var v)           | getUnique v == uq = Var (localiseId v)
  go (App f x)         = App (go f) (go x)
  go (Lam b e)         = Lam b (go e)
  go (Cast e co)       = Cast (go e) co
  go (Tick t e)        = Tick t (go e)
  go (Case s b t alts) = Case (go s) b t [ Alt c bs (go r) | Alt c bs r <- alts ]
  go e                 = e

-- | Inline non-recursive lets of a copy of the expression. Casts are
-- kept: they carry the typing information GHC's rule machinery needs;
-- 'alphaEq' erases them on its own when comparing.
inlineLets :: CoreExpr -> CoreExpr
inlineLets expr =
  case expr of
    Let (NonRec b rhs) body ->
      inlineLets (easySubstFunc body b rhs)
    App f x ->
      App (inlineLets f) (inlineLets x)
    Lam b e ->
      Lam b (inlineLets e)
    Cast e co ->
      Cast (inlineLets e) co
    Tick t e ->
      Tick t (inlineLets e)
    Case s b ty alts ->
      Case (inlineLets s) b ty [ Alt c bs (inlineLets r) | Alt c bs r <- alts ]
    _ -> expr

-- | run 3 times in cyrcle
--
-- * simpleOptExpr
-- * inline created @let@ expressions
-- * check if any beta-reductions or case-of-constructor redexes
-- * if yes repeat
--   (one simpleOptExpr pass may expose new redexes, e.g. a case
--   scrutinee becomes visible only after the outer case is reduced)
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
      case find isSimplRedex (universe no_lets_expr) of
        Just _  -> go (n + 1) no_lets_expr
        Nothing -> return no_lets_expr

    isSimplRedex (App (Lam _ _) _) = True
    isSimplRedex (Case scrut _ _ _) = isConScrut scrut
    isSimplRedex _                  = False

    isConScrut s = case collectArgs s of
      (Var v, _) -> isJust (isDataConId_maybe v)
      _          -> False


-- | Substitute rules. lookupRule wrapper
substRule :: [PostlDef] -> CoreExpr -> KernelM CoreExpr
substRule pstls expr =
  do
    hscEnv <- gets st_hscenv
    let opts   = initSimplifyExprOpts (hsc_dflags hscEnv) (hsc_IC hscEnv)

    euc <- liftIO initExternalUnitCache
    eps <- liftIO (eucEPS euc)

    let fam_envs =  ( eps_fam_inst_env eps
                    , extendFamInstEnvList emptyFamInstEnv $ se_fam_inst opts
                    )
        rules = map pstl_rule pstls
        simpl_env = mkSimplEnv (se_mode opts) fam_envs
        ru_rhs_fv = map ruleRhsFreeVars rules
        fv_set    = foldl unionUniqSets (exprFreeVars expr) ru_rhs_fv
        -- NOTE order is important. We want to preserve modified pstl_fid
        fv_idInfo_set = fv_set `addListToUniqSet` map pstl_fid pstls
        my_in_scope   = getInScope simpl_env `extendInScopeSetSet` fv_idInfo_set
        my_env        = setInScopeSet simpl_env my_in_scope

    let
      ru_opts         = seRuleOpts my_env           :: RuleOpts
      in_scope_env = getUnfoldingInRuleMatch my_env :: InScopeEnv
      act_fun      = activeRule (seMode my_env)     :: Activation -> Bool
      rules_id_str = show $ map (prettyString . pstl_id) pstls
      (Var f_target, args_targetgs) = collectArgs expr

    -- GHC selects rules by the head name before matching (its RuleBase
    -- is keyed on the function name); the matcher itself assumes the
    -- rule template's argument spine lines up with the target spine.
    let fn_rules = filter ((== getName f_target) . ru_fn) rules
    when (null fn_rules && not (null rules)) $ do
      logMsg $ "Rule `" ++ rules_id_str ++ "` not fired.\n"
      throwError $ "Rule `" ++ rules_id_str ++ "` does not apply here." ++
        "\nThe rule rewrites about `" ++ nameWithMod (ru_fn (pstl_rule (head pstls))) ++
        "`, the rewrite site head is `" ++ nameWithMod (getName f_target) ++ "`." ++
        "\nExpr:\n" ++ prettyExpr expr ++ "\n"
    case lookupRule ru_opts in_scope_env act_fun f_target args_targetgs fn_rules of
      Nothing -> do
        logMsg     $ "Rule `" ++ rules_id_str ++ "` not fired." ++ "\n"
        throwError $ "Rule `" ++ rules_id_str ++ "` not fired." ++
          "\nRule:\n" ++ prettyString pstls ++
          "\nExpr:\n" ++ prettyExpr expr ++ "\n"
      Just (applied_rule, new_expr) -> do
          logMsg $ "Rule fired:" ++ rules_id_str ++ "\n"
          return $ reapplyExtraArgs applied_rule new_expr

  where
    reapplyExtraArgs applied_rule new_expr = mkApps new_expr (leftoverArgs applied_rule)
    leftoverArgs ap_ru = drop (ruleArity ap_ru) $ snd (collectArgs expr)


---- FUNEXT CLOSURE (trusted)
-- | Peel eta layers, innermost first: @\v -> H .. v@ with @v@ not
-- free in the rest becomes @H ..@. Stops at the first binder that
-- cannot be peeled. Trusted: eta is a semantic principle the kernel
-- already commits to ('EtaAt').
etaCollapse :: CoreExpr -> CoreExpr
etaCollapse (Lam b body)
  | (h, args)  <- collectArgs body'
  , not (null args)
  , Var b      <- last args
  , not (b `elemVarSet` foldr (unionVarSet . exprFreeVars) emptyVarSet (h : init args))
  = etaCollapse (mkCoreApps h (init args))
  where
    body' = etaCollapse body
etaCollapse e = e

-- | Is the expression exactly the given variable?
isVarOf :: Id -> CoreExpr -> Bool
isVarOf b (Var v) = b == v
isVarOf _ _       = False

-- | The funext closure of a registered rule: from a pointwise rule
-- @L v1 .. vn = R v1 .. vn@ (the trailing arguments of both sides are
-- exactly the value binders of the rule) build the rule @F = G@
-- between the eta-collapsed sides @F = λv1..vn. L@, @G = λv1..vn. R@.
-- Extensionality is a semantic principle of the same standing as
-- eta, so the derivation stays trusted; its applicability condition
-- is checked here. The derived rule is never registered: it only
-- fires inside an 'ExtRuleAt' step of this same postulate.
funextClosedPstl :: PostlDef -> KernelM PostlDef
funextClosedPstl pstl =
  case pstl_rule pstl of
    Rule{ru_bndrs = ru_bndrs} -> do
      let val_bndrs = filter (\b -> not (isTyVar b) && not (isDictId b)) ru_bndrs
          appliedToBinders e =
            let (_, args) = collectArgs e
                trailing  = drop (length args - length val_bndrs) args
            in  length args >= length val_bndrs
                && and (zipWith isVarOf val_bndrs trailing)
          f = etaCollapse (mkLams val_bndrs (pstl_lhs pstl))
          g = etaCollapse (mkLams val_bndrs (pstl_rhs pstl))
          kept_bndrs = filter (`notElem` val_bndrs) ru_bndrs
          -- A rule binds only what its own template mentions: a kept
          -- binder absent from a side's argument list would survive a
          -- match un-instantiated, keeping the declaration's own
          -- binder in the rewrite result. Casts and binder types do
          -- not count: the matcher does not instantiate them.
          inTemplate b e = let (_, args) = collectArgs e in any (occursIn b) args
          occursIn b (Var v)   = b == v
          occursIn b (Type t)  = b `elemVarSet` tyCoVarsOfType t
          occursIn b (App f a) = occursIn b f || occursIn b a
          occursIn b (Lam _ e) = occursIn b e
          occursIn b (Tick _ e) = occursIn b e
          occursIn b (Let (NonRec _ r) e) = occursIn b r || occursIn b e
          occursIn b (Case s _ _ alts) = occursIn b s || any (\(Alt _ _ r) -> occursIn b r) alts
          occursIn _ _ = False
          notApplicable = "Rule `" ++ prettyString (pstl_id pstl) ++ "` is not extensionally applicable."
      if appliedToBinders (pstl_lhs pstl) && appliedToBinders (pstl_rhs pstl)
        then case filter (\b -> not (inTemplate b f && inTemplate b g)) kept_bndrs of
          (b:_) -> throwError $ notApplicable ++
            "\nThe rule binder `" ++ prettyString b ++ "` does not occur on both sides of the equation.\n"
          [] -> do
            hscEnv <- gets st_hscenv
            case mkRulePstl hscEnv (pstl_id pstl) kept_bndrs f g of
              Just ext_pstl -> return ext_pstl
              Nothing -> throwError $ notApplicable ++ "\nThe eta-closed side must be a function application.\n"
        else throwError $ notApplicable ++ "\nBoth ends of the chain must apply all value arguments of the lemma.\n"
    _ -> throwError $
      "Rule `" ++ prettyString (pstl_id pstl) ++ "` is not extensionally applicable." ++
      "\nNot a plain rewrite rule.\n"


---- POSTULATE REGISTRY
-- | Helper creating PostlDef
mkRulePstl :: HscEnv -> Id -> [CoreBndr] -> CoreExpr -> CoreExpr -> Maybe PostlDef
mkRulePstl hscEnv pstl_id pstl_binds pstl_lhs pstl_rhs =
  case lhs_func of
        Var fid -> Just $ mkRuleHelper (getName fid) fid
        _       -> Nothing
  where
    (lhs_func, lhs_args) = collectArgs pstl_lhs
    mkRuleHelper lhs_f_name f_id = PostlDef pstl_id f_infoId rule pstl_lhs pstl_rhs
      where
        rule = mkRule
          (getModule hscEnv)
          False
          True
          (mkFastString ("my-rule-" ++ getStrById pstl_id))
          AlwaysActive
          lhs_f_name
          pstl_binds
          lhs_args
          pstl_rhs
        f_infoId = modifyIdInfo (`setRuleInfo` RuleInfo [rule] emptyDVarSet) f_id
        getModule = mainModIs . hsc_HUE

madePostulate :: Id -> Theorem -> KernelM ()
madePostulate fn_id thm =
  do
    unless (null (thmCtx thm)) $
      throwError $
        "Internal error. The proof still depends on hypotheses that were not discharged." ++
        concat ["\n  " ++ prettyExpr (hyp_lhs h) ++ " = " ++ prettyExpr (hyp_rhs h) | h <- thmCtx thm] ++ "\n"
    (f_id, f_body)     <- getBodyByFuncId fn_id
    let (pstl_binds, _) = collectBinders f_body
    hscEnv             <- gets st_hscenv
    case mkRulePstl hscEnv f_id pstl_binds (thmLeft thm) (thmRight thm) of
      Nothing -> logMsg $ "Can't make postulate from `" ++ prettyString f_id ++
        "`.\n  Pstl_lhs must be of form (f e1 .. en) where f is not forall'd.\n"
      Just new_postl -> do
        logMsg $ "Made new postulate from: " ++ prettyString f_id ++ "\n"
        modify (\st -> st { st_postldefs = new_postl : st_postldefs st})


---- JUDGMENT
cmpCnvrs :: CoreExpr -> CoreExpr -> KernelM ()
cmpCnvrs e_cntr e | alphaEq e_cntr e = logMsg "Compare result: True\n"
cmpCnvrs e_cntr e =
  do
    logMsg $
      "EXPR: " ++ prettyExpr e ++ "\n" ++
      "==?==\n" ++
      "CNTR: " ++ prettyExpr e_cntr ++ "\n" ++
      "Compare result: False\n"
    throwError $ "Error. Not equal." ++
      "\n\nExpected: " ++ prettyExpr e_cntr ++
      "\n\n    Got: " ++ prettyExpr e ++ "\n"
