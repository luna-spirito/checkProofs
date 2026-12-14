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
  induction over one or several such cases) and the compositors 'transThm', 'symThm'
  and 'congrThm'. A bug in the untrusted tactic layer ("CheckProofs")
  can only make a proof fail, never produce a false theorem.
* trusted rule services built on GHC's own rewriting machinery:
  definitional unfolding via @substExpr@, postulate rules via
  @lookupRule@, normalization via @simpleOptExpr@
* the postulate registry: every successfully proved declaration
  becomes a rewrite rule for later @Prop@ steps
* the law registry: a law stated by a class method is an axiom about
  the class dictionary ('madeLaw') that every instance has to prove
  ('dischargeLaw'; 'undischargedLaws' lists what is still open). A
  rule keeps the laws its proof used as its conditions ('fireRule'):
  used at a dictionary variable, a law is a hypothesis of the theorem;
  used at the dictionary of an instance, it must be proved for it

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
  , kernelEvidence
  , postThm
  , transThm
  , symThm
  , congrThm
  , casesThm
    -- * Induction support
  , InductionPlan
  , ipVar
  , ipBranchIhs
  , ipOthers
  , CaseProposal(..)
  , IndCase
  , icCase, icBranchIhs
  , caseHyp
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
  , pstl_fid
  , FuncDef
    -- * Laws of type classes
  , LawDef
  , lawId
  , lawClass
  , lawPstl
  , lawRules
  , dictClassArgs
  , defaultMethodOf
  , madeLaw
  , lawGoal
  , lawOwnBinds
  , dischargeLaw
  , undischargedLaws
  ) where

import GHC.Core
import GHC.Core.Map.Type (DeBruijn(..), deBruijnize, extendCME, extendCMEs
                         , emptyCME, CmEnv
                         , eqDeBruijnType, eqDeBruijnVar)
import GHC.Core.TyCo.Rep (Type(..), scaledThing)
import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.TyCo.Subst (substTy)
import GHC.Core.Class ( Class, classMethods, classTyVars )
import GHC.Core.Predicate ( isDictTy )
import GHC.Plugins hiding (getModule, appPrec)

import Control.Monad.State.Lazy ( StateT, gets, modify, get )
import Control.Applicative ( (<|>) )
import Control.Monad ( when, unless, forM_, guard, forM )
import Control.Monad.Except ( ExceptT, MonadError(..) )
import Data.List ( find, intercalate, unsnoc, elemIndex, nubBy, partition )
import Data.Maybe ( catMaybes, isJust, fromJust )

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
-- kernel: only 'madePostulate' and 'madeLaw' create these, so a forged
-- rule cannot reach 'kernelStep'.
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
  pstl_rhs    :: CoreExpr,

  -- | The laws the proof of the rule used at a dictionary variable of
  -- its own, with that binder: the rule holds for a dictionary only
  -- where these laws do ('fireRule'). A law's own rule is conditional
  -- on itself at the dictionary of its statement.
  pstl_conds  :: [(Id, Id)]
}

instance Outputable PostlDef where
  ppr p =
    text "PostlDef"
      $$ nest 2 (
           text "id:"   <+> ppr (pstl_id p)
        $$ text "fid:"  <+> ppr (pstl_fid p)
        $$ text "rule:" <+> ppr (pstl_rule p)
      )

-- | A law of a type class: the equation a class method states as its
-- default definition, e.g.
--
-- > class Functor f => FunctorL f where
-- >   fmapId :: f a -> f a
-- >   fmapId xs = fmap id xs === xs
--
-- Nothing proves the statement at the class: it is an axiom about the
-- class dictionary, and what makes it true is that every instance of
-- the class in the program defines the method with a proof of the
-- statement for that instance ('dischargeLaw'; 'undischargedLaws'
-- tells when one does not). Abstract outside the kernel: only
-- 'madeLaw' creates these.
data LawDef = LawDef {
  -- | The class method the law is attached to.
  law_method :: Id,

  -- | The class whose instances must prove the law.
  law_class  :: Class,

  -- | The binders of the statement, in order: the class type
  -- variables, the class dictionary, then the method's own.
  law_binds  :: [CoreBndr],

  -- | The class dictionary binder of the statement.
  law_dict   :: Id,

  -- | The statement.
  law_lhs    :: CoreExpr,
  law_rhs    :: CoreExpr,

  -- | The statement as a registered rule.
  law_pstl   :: PostlDef
}

-- | The class method a law is attached to; also the name it is used
-- by (@T.law 'fmapId@).
lawId :: LawDef -> Id
lawId = law_method

-- | The class whose instances prove the law.
lawClass :: LawDef -> Class
lawClass = law_class

-- | The statement as a registered rule: the law fires where a
-- dictionary of its class is in scope.
lawPstl :: LawDef -> PostlDef
lawPstl = law_pstl

-- | A hypothesis of a theorem's context: an assumed equation, of one
-- of two kinds. An induction hypothesis comes only from a verified
-- plan ('indPlan', and 'caseHyp' for the goal of one of its cases):
-- @lhs[v := b] = rhs[v := b]@ for a field binder @b@ of a branch. A
-- law ('hyp_law') comes from a rule fired at a dictionary variable
-- ('fireRule'): the law, stated for that variable @b@. A tactic can
-- forge neither: the constructor is not exported.
data Hyp = Hyp {
  hyp_binder :: Id,
  hyp_lhs    :: CoreExpr,
  hyp_rhs    :: CoreExpr,

  -- | The method stating the assumed law; 'Nothing' for an induction
  -- hypothesis.
  hyp_law    :: Maybe Id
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

-- | A case as the checker proposes it for an induction: a case line
-- splitting on a variable, with the lines around it at its position.
-- The kernel verifies the shape ('indPlan') before it becomes part of
-- a plan as an 'IndCase'.
data CaseProposal = CaseProposal {
  ca_case :: CoreExpr,     -- ^ the case expression
  ca_lhs  :: CoreExpr,     -- ^ the lines around the case, at its position
  ca_rhs  :: CoreExpr
}

-- | A verified case of an induction plan, created only by 'indPlan':
-- the split variable, the case tree, the goal lines and, per live
-- branch, the hypotheses the branch may assume.
data IndCase = IndCase {
  ic_var      :: Id,
  ic_case     :: CoreExpr,
  ic_lhs      :: CoreExpr,
  ic_rhs      :: CoreExpr,
  ic_branches :: [[Hyp]]
}

-- | A verified induction plan: cases proved by one induction. Created
-- only by 'indPlan'. The conclusion is the goal of the main case.
data InductionPlan = InductionPlan {
  ip_main   :: IndCase,
  ip_others :: [IndCase]
}

-- | The variable the main case splits on.
ipVar :: InductionPlan -> Id
ipVar = ic_var . ip_main

-- | The per-branch induction hypotheses of the main case, in the same
-- order as 'caseSplitLeaves' (and so as the branch conversions).
ipBranchIhs :: InductionPlan -> [[Hyp]]
ipBranchIhs = ic_branches . ip_main

-- | The other cases of the plan, each proved together with the main
-- one, in the order they were proposed.
ipOthers :: InductionPlan -> [IndCase]
ipOthers = ip_others

-- | The per-branch hypotheses of a case, in 'caseSplitLeaves' order.
icBranchIhs :: IndCase -> [[Hyp]]
icBranchIhs = ic_branches

-- | The case expression of a case.
icCase :: IndCase -> CoreExpr
icCase = ic_case

-- | The goal of a case, as a hypothesis. It is the one a branch gets
-- for a binder the case splits on.
caseHyp :: IndCase -> Hyp
caseHyp c = Hyp { hyp_binder = ic_var c, hyp_lhs = ic_lhs c, hyp_rhs = ic_rhs c
                , hyp_law = Nothing }
-- | The state the kernel runs in: function tables, the postulate
-- registry, the law registry, the GHC session, the debug log (most
-- recent first; the caller splices it out), the stack of scopes opened
-- by 'withScope' and the stack of hypothesis frames.
data KernelST = KernelST {
  st_funcdefs    :: [FuncDef],
  st_base_defs   :: [FuncDef],
  st_postldefs   :: [PostlDef],

  -- | The laws of the program's classes, most recent first.
  st_laws        :: [LawDef],

  -- | The instances that proved a law: the dictionary of the
  -- instance, the method of the law and the declaration that proved
  -- it, most recent first.
  st_lawinsts    :: [(Id, Id, Id)],

  st_hscenv      :: HscEnv,
  ks_log         :: [LogNode],
  ks_frames      :: [(String, [LogNode])],
  st_hyps        :: [[Hyp]]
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

-- | 'prettyString' on one line, however long: for the log, where
-- line-wrapped code inside the tree is unreadable.
prettyRaw :: (Outputable a) => a -> String
prettyRaw =
  renderWithContext (defaultSDocContext { sdocLineLength = 1000000 })
    . withPprStyle defaultUserStyle . ppr

-- | Are these the same identifier?
sameId :: Id -> Id -> Bool
sameId a b = getUnique a == getUnique b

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
    -- ^ @plugCtx ctx site@ equals the registered rule fired at @site@
    -- /as a function equation/ ('extRewrite'): from a pointwise rule
    -- @L v1 .. vn = R v1 .. vn@, either the /funext closure/ @F = G@
    -- between the eta-collapsed sides, or the rule itself under an eta
    -- expansion of a site it does not apply to as it stands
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
-- branch's own hypotheses, and 'madePostulate', 'madeLaw' and
-- 'dischargeLaw' accept only theorems with an empty context.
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
          (lookup_expr, hyps) <- fireRule pstl site
          simpl_expr <- simplifyOptFunc (plugCtx ctx lookup_expr)
          return (plugCtx ctx site, simpl_expr, hyps)

      ExtRuleAt ctx site pstl ->
        withScope ("ExtRuleAt " ++ prettyString (pstl_id pstl)) $
          do
            checkRegistered pstl
            (lookup_expr, hyps) <- extRewrite pstl site
            simpl_expr  <- simplifyOptFunc (plugCtx ctx lookup_expr)
            return (plugCtx ctx site, simpl_expr, hyps)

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

-- | Prove two whole lines convertible by the trusted normalizer, up to
-- the resolution of dictionary evidence ('resolveEvidence'): the law of
-- an instance is stated with the class operations of the instance's
-- dictionary, the instance's own proof names its components. The
-- theorem is about the lines as given. The resolved forms go to the
-- log when they differ: without their dictionaries the two lines read
-- the same, which is why they were compared this way.
kernelEvidence :: CoreExpr -> CoreExpr -> KernelM Theorem
kernelEvidence ctl e =
  withScope "kernelEvidence" $
    do
      n_ctl <- resolveEvidence ctl
      n_e   <- resolveEvidence e
      unless (alphaEq n_ctl n_e) $ logMsg $
        "After the resolution of the evidence (dictionaries shown):\n" ++
        "  " ++ prettyRaw n_ctl ++ "\n  ==?==\n  " ++ prettyRaw n_e ++ "\n"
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
-- | Build a verified induction plan for a case, if the case has the
-- supported shape, proving it together with every one of the @others@
-- that has the supported shape too (one of any other shape is left
-- out and gives no hypothesis). The cases are independent: nothing ties
-- one to a field of another. The plan records, per case and per live
-- branch, the hypotheses the branch may assume: for each field binder
-- @b@ of the branch, the goal @lhs[v := b] = rhs[v := b]@ of every case
-- of the plan whose split variable @v@ has the type of @b@. Nothing is
-- installed here: the checker scopes the hypotheses around each
-- branch.
--
-- The accepted shape is deliberately narrow: one @case@ on a free
-- variable, every constructor explicitly (no default/literal
-- alternatives), exactly one leaf per alternative (no nested pattern
-- matches), a plain @data@ type, and no recursive occurrence of that
-- type in its fields but as a whole field @D args@ or as one whole
-- argument of another type constructor application in a field (e.g.
-- @[D args]@).
--
-- The cases are proved by one induction on the subterm relation: a
-- branch may assume every goal for the fields of its constructor
-- application and proves its own goal for it. The relation is
-- well-founded, so every goal holds for every value. A nested data
-- type such as @data Rose a = Rose a [Rose a]@ is covered by the case
-- on the rose together with a case on a list of roses.
indPlan :: CaseProposal -> [CaseProposal] -> KernelM (Maybe InductionPlan)
indPlan main others =
  withScope "indPlan" $
    do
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
              return $ Just InductionPlan { ip_main = main', ip_others = more' }
  where
    describe IndCase{ ic_var = v, ic_branches = bss } =
      "`" ++ prettyString v ++ "` (" ++ counted (length bss) "branch" "branches" ++
      ", " ++ counted (length (concat bss)) "hypothesis" "hypotheses" ++ ")"
    counted n one many = show n ++ " " ++ (if n == 1 then one else many)
    more_cases []  = ""
    more_cases [k] = " and 1 more case: " ++ describe k
    more_cases ks  = " and " ++ show (length ks) ++ " more cases: " ++ intercalate ", " (map describe ks)

    -- the case as an induction case, if it has the supported shape;
    -- @what@ names the attempt in the log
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
                        Left e       -> unavailable what ("case split: " ++ e)
                        Right leaves -> return (Just leaves)
                      case mleaves of
                        Nothing -> return Nothing
                        Just leaves
                          | length leaves /= length alts ->
                              unavailable what "the case has nested pattern matches"
                          | not (all (onlySplitVar v) leaves) ->
                              unavailable what "the case refines a nested pattern"
                          | otherwise -> return $ Just IndCase
                              { ic_var      = v
                              , ic_case     = case_expr
                              , ic_lhs      = lhs
                              , ic_rhs      = rhs
                              , ic_branches = []
                              }
        _ -> unavailable what "the line is not a single case on a variable"

    unavailable what why = do
      logMsg $ what ++ " not available: " ++ why ++ ".\n"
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

    caseAlts (Case _ _ _ alts) = alts
    caseAlts _                 = []

    -- per field binder of a branch, the goal of every case of the plan
    -- whose split variable has the binder's type
    branchFor kases (Alt _ bs _) = concat [ goal b k | b <- bs, k <- kases ]

    -- the goal @l = r@ of the case on @u@, for the binder @b@
    goal b k
      | eqType (idType b) (idType (ic_var k)) =
          [ Hyp { hyp_binder = b
                , hyp_lhs    = substVars [(ic_var k, Var b)] (ic_lhs k)
                , hyp_rhs    = substVars [(ic_var k, Var b)] (ic_rhs k)
                , hyp_law    = Nothing } ]
      | otherwise = []

    positiveData tc =
      let tys = mkTyVarTys (tyConTyVars tc)
      in all (all (positiveField tc) . fieldTys tys) (tyConDataCons tc)

    fieldTys tys dc = map scaledThing (dataConInstArgTys dc tys)

    viewTy ty = maybe ty id (coreView ty)

    -- A recursive occurrence is allowed only as a whole: the field
    -- type @D args@ itself, or one whole argument of another type
    -- constructor application, e.g. @[D args]@. Any other occurrence of
    -- @D@ in a field is rejected.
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

-- | Discharge the hypotheses of a verified induction plan. Every branch
-- theorem must prove the substituted goal lines of its case (checked by
-- 'casesThm'), and the context of each branch must consist of its own
-- hypotheses plus the hypotheses already in scope from enclosing
-- inductions. The conclusion is the goal of the main case: it keeps the
-- enclosing hypotheses and drops the plan's own.
indThm :: InductionPlan -> [Theorem] -> [[Theorem]] -> KernelM Theorem
indThm plan branch_thms others_thmss =
  withScope "indThm" $
    do
      let main  = ip_main plan
          others = ip_others plan
          own    = concat (ic_branches main) ++ concat (concatMap ic_branches others)
      in_scope <- currentHyps
      let outer = filter (\h -> not (any (sameHyp h) own)) in_scope
          available ihs h = isJust (hyp_law h) || any (sameHyp h) ihs || any (sameHyp h) outer
          checkCtx what ihs thm =
            let stray = filter (not . available ihs) (thmCtx thm)
            in unless (null stray) $
                 throwError $
                   "Induction " ++ what ++ " used a hypothesis that is not available in it." ++
                   concat ["\n  " ++ prettyExpr (hyp_lhs h) ++ " = " ++ prettyExpr (hyp_rhs h) | h <- stray] ++ "\n"
          -- the branches of case @k@ of the plan: checked, and glued
          -- into the theorem of the case's goal
          checkCase :: Int -> IndCase -> [Theorem] -> KernelM Theorem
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
      sequence_ [ checkCase k kase thms
                | (k, (kase, thms)) <- zip [2 :: Int ..] (zip others others_thmss) ]
      thm <- checkCase 1 main branch_thms
      return thm { thmCtx = filter (\h -> not (any (sameHyp h) own)) (thmCtx thm) }

-- | Guard for 'RuleAt': the fired rule must come from the registry of
-- proved declarations or of laws.
checkRegistered :: PostlDef -> KernelM ()
checkRegistered pstl = do
  postl_defs <- gets st_postldefs
  laws       <- gets st_laws
  let registered = map pstl_id postl_defs ++ map (pstl_id . law_pstl) laws
  case any (== pstl_id pstl) registered of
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

-- | The type a function type returns, under its arguments.
resultType :: Type -> Type
resultType ty = case splitFunTy_maybe ty of
  Just (_, _, _, res) -> resultType res
  Nothing             -> ty

-- | Does a definition produce dictionary evidence? An instance
-- dictionary (@$f…@), a class operation or superclass selector
-- (@$p1…@), or a function returning a dictionary (the compiler's
-- helpers, @$c…@). A plain dictionary variable does not: it is
-- evidence, not a definition of it.
producesEvidence :: Id -> Bool
producesEvidence v =
  isDFunId v || isClassOpId v
  || case splitFunTy_maybe (dropForAlls (idType v)) of
       Just _  -> isDictTy (resultType (dropForAlls (idType v)))
       Nothing -> False

-- | Every variable the expression mentions on its term level. GHC's own
-- free-variable functions leave out global definitions that have an
-- unfolding, class operations among them, which are evidence to
-- resolve here.
exprVars :: CoreExpr -> [Id]
exprVars e = [ v | Var v <- universe e ]

-- | Resolve the dictionary evidence of an expression: every occurrence
-- of a definition that produces evidence ('producesEvidence') is
-- replaced by its body, the result is simplified, and the round is
-- repeated while it brought something new. Two spellings of the same
-- evidence then reach the same expression: what a class operation
-- selects from an instance dictionary, and the instance's own component
-- it was built from. Only definitions are unfolded, so an expression
-- is convertible to its resolution ('kernelEvidence' builds on that);
-- a definition without a known body is left alone.
resolveEvidence :: CoreExpr -> KernelM CoreExpr
resolveEvidence = go (0 :: Int)
  where
    go n e = do
      let producers = nubBy (\a b -> getUnique a == getUnique b)
                      [v | v <- exprVars e, producesEvidence v]
      unfolded <- catMaybes <$> mapM unfoldIn producers
      case unfolded of
        [] -> return e
        _  -> do
          when (n >= limit) $ throwError $
            "Unexpected expression. Dictionary evidence needs more than " ++ show limit ++
            " rounds to resolve. Expr:\n" ++ prettyExpr e ++ "\n"
          r <- simplifyOptFunc (foldl (\x f -> f x) e unfolded)
          go (n + 1) r

    -- the rewriting of @e@ by the body of @v@; 'Nothing' when @v@ has
    -- no body the kernel knows of
    unfoldIn v =
      do
        r <- (Right <$> getBodyByFuncId v) `catchError` (return . Left)
        case r of
          Left _     -> logMsg ("No body for evidence: " ++ prettyString v ++ "\n") >> return Nothing
          Right (fl_id, body) ->
            return $ Just (\x -> easySubstFunc (localiseOcc v x) fl_id body)

    limit = 10 :: Int


-- | Normalize the dictionary projections of a law goal: a superclass
-- selector applied to a concrete instance dictionary is replaced by
-- the dictionary GHC's simplifier leaves in proof terms, while a
-- selector on a dictionary variable and the instance dictionary itself
-- stay as written. The rule made from the proof then matches proofs
-- with the same spelling.
normaliseLawGoal :: CoreExpr -> KernelM CoreExpr
normaliseLawGoal = go (0 :: Int)
  where
    go n e = do
      let targets = nubBy (\a b -> getUnique a == getUnique b) (goalTargets e)
      unfolded <- catMaybes <$> mapM unfoldIn targets
      case unfolded of
        [] -> return e
        _  -> do
          when (n >= limit) $ throwError $
            "Unexpected expression. Law dictionary projections need more than " ++
            show limit ++ " rounds. Expr:\n" ++ prettyExpr e ++ "\n"
          r <- simplifyOptFunc (foldl (\x f -> f x) e unfolded)
          go (n + 1) r

    unfoldIn v =
      do
        r <- (Right <$> getBodyByFuncId v) `catchError` (return . Left)
        case r of
          Left _ -> logMsg ("No body for evidence: " ++ prettyString v ++ "\n") >> return Nothing
          Right (fl_id, body) ->
            return $ Just (\x -> easySubstFunc (localiseOcc v x) fl_id body)

    goalTargets e = concatMap at (universe e)
      where
        at node = case collectArgs (noCast node) of
          (Var f, args)
            | isDictHelper f -> [f]
            | isDictSelector f
            , let dfuns = [ d | a <- args, not (isTypeArg a)
                              , let (h, _) = collectArgs (noCast a)
                              , Var d <- [h], isDFunId d ]
            , not (null dfuns) -> f : dfuns
          _ -> []

    isDictSelector f =
      isClassOpId f && isDictTy (resultType (dropForAlls (idType f)))

    isDictHelper f =
      not (isDFunId f) && not (isClassOpId f)
      && case splitFunTy_maybe (dropForAlls (idType f)) of
           Just _ -> isDictTy (resultType (dropForAlls (idType f)))
           Nothing -> False

    limit = 10 :: Int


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
-- | The registered rule at @site@ as a function equation: the funext
-- closure ('funextClosedPstl') where it fires; else, at a site of
-- function type that the pointwise rule does not reach, the rule itself
-- under an eta expansion of the site ('etaPointwise'); with the
-- hypotheses the firing assumes ('fireRule'). The failure of the
-- closure is what is reported; the expansion's reason goes to the log.
extRewrite :: PostlDef -> CoreExpr -> KernelM (CoreExpr, [Hyp])
extRewrite pstl site =
  do
    r <- (Right <$> closed) `catchError` (return . Left)
    case r of
      Right x -> return x
      Left e  -> do
        p <- (Right <$> etaPointwise pstl site) `catchError` (return . Left)
        case p of
          Right (Just x) -> return x
          _              -> do
            logMsg (either id (const "The site is not of a shape an eta expansion applies to.\n") p)
            hint <- missingDictionary pstl site
            throwError (e ++ hint)
  where
    closed = do
      ext_pstl <- funextClosedPstl pstl
      fireRule ext_pstl site

-- | The pointwise rule under an eta expansion of @site@. From
-- @L v1 .. vn = R v1 .. vn@ (the rule) follows, by functionality and
-- eta, the same for a function: @\w1 .. wm. S w1 .. wn@ rewrites to
-- @\w1 .. wm. R'@ for any terms @wi@, so also for fresh variables bound
-- around it — what the rewrite of @S@ is. @m@ is what the rule's
-- left-hand side applies as terms beyond the site (@m == 0@ needs no
-- expansion); the variables are fresh and typed as the site demands, so
-- the result is well scoped whatever the rule's binders. 'Nothing' when
-- the site is of no such shape.
etaPointwise :: PostlDef -> CoreExpr -> KernelM (Maybe (CoreExpr, [Hyp]))
etaPointwise pstl site =
  case collectArgs site of
    (Var _, _) | m > 0 -> Just <$> expand m in_scope [] site
    _                  -> return Nothing
  where
    m = length (termArgs (pstl_lhs pstl)) - length (termArgs site)
    termArgs e = [ a | a <- snd (collectArgs e), not (isTypeArg a) ]
    in_scope = mkInScopeSet (exprFreeVars site) `extendInScopeSetSet`
                 mkVarSet (ruleBinders (pstl_rule pstl))
    ruleBinders rule = case rule of
      Rule { ru_bndrs = bs } -> bs
      _                      -> []
    expand 0 _ ws e =
      do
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
            case mkRulePstl hscEnv (pstl_id pstl) kept_bndrs (pstl_conds pstl) f g of
              Just ext_pstl -> return ext_pstl
              Nothing -> throwError $ notApplicable ++ "\nThe eta-closed side must be a function application.\n"
        else throwError $ notApplicable ++ "\nBoth ends of the chain must apply all value arguments of the lemma.\n"
    _ -> throwError $
      "Rule `" ++ prettyString (pstl_id pstl) ++ "` is not extensionally applicable." ++
      "\nNot a plain rewrite rule.\n"


---- RULE CONDITIONS (trusted)
-- | Fire the rule at @site@, watching its conditions ('pstl_conds'):
-- each law the rule is conditional on must hold for the dictionary the
-- match puts in place of its binder, or the rule does not fire here.
-- The dictionary is read off the match itself: template and site are
-- the same application up to what the rule's variables stand for
-- ('instantiation'). A dictionary variable leaves the law as a
-- hypothesis of the theorem — the proof is then made under it, and
-- 'madePostulate' lets the declaration keep it only as a dictionary
-- argument of its own. The dictionary of an instance must have proved
-- the law already ('dischargeLaw'): so a proof never gets to use the
-- law of an instance whose proof is not done, its own included.
fireRule :: PostlDef -> CoreExpr -> KernelM (CoreExpr, [Hyp])
fireRule pstl site =
  do
    r <- (Right <$> substRule [pstl] site) `catchError` (return . Left)
    case r of
      Right expr -> (,) expr . concat <$> mapM (condition site) (pstl_conds pstl)
      Left e     -> do
        extra <- missingDictionary pstl site
        throwError $ if null extra
          then e
          else "Rule `" ++ prettyString (pstl_id pstl) ++ "` not fired." ++ extra
  where
    condition site (method, b) =
      do
        st  <- get
        law <- case [ law | law <- st_laws st, sameId method (law_method law) ] of
          (law : _) -> return law
          []        -> throwError "Internal error. A rule is conditional on a law that is not registered.\n"
        case instantiation b (pstl_lhs pstl) site of
          Just (Right e) -> justified law e
          _ -> throwError $
            "Rule `" ++ prettyString (pstl_id pstl) ++ "` is conditional on the law `" ++
            prettyString method ++ "` at a dictionary the expression does not show.\n"

    -- the law must hold for this dictionary
    justified law e =
      case collectArgs (noCast e) of
        (Var d, _) | isDFunId d ->
          do
            st <- get
            let proved = any (\(d', m, _) -> sameId d' d && sameId m (law_method law)) (st_lawinsts st)
                local  = any (sameId d) (map fst (st_funcdefs st ++ st_base_defs st))
            unless proved $ throwError $
              "The law `" ++ prettyString (law_method law) ++ "` is not proved for the instance `" ++
              prettyString d ++ "`: the proof of an instance cannot use the law it is to prove, and it cannot" ++
              " use one whose proof is not checked yet.\n" ++
              (if local then "Declare the instances it uses the laws of, with their proofs, first.\n"
                        else "This instance is defined in another module, where its proof is out of the checker's reach.\n")
            logMsg $ "Law `" ++ prettyString (law_method law) ++ "` at the instance dictionary " ++
                      prettyString d ++ ".\n"
            return []
        _ | Var v <- noCast e ->
            do
              logMsg $ "Law `" ++ prettyString (law_method law) ++ "` assumed for the dictionary " ++ prettyString v ++ ".\n"
              return [ Hyp { hyp_binder = v
                           , hyp_lhs = substVars [(law_dict law, e)] (law_lhs law)
                           , hyp_rhs = substVars [(law_dict law, e)] (law_rhs law)
                           , hyp_law = Just (law_method law) } ]
        _ -> throwError $
          "Rule `" ++ prettyString (pstl_id pstl) ++ "` is conditional on the law `" ++
          prettyString (law_method law) ++ "`, which holds for a dictionary of class " ++
          prettyString (law_class law) ++ " or for an instance that proved it, and not for:\n  " ++
          prettyExpr e ++ "\n"

-- | What @site@ has where @template@ has the dictionary @b@: the two
-- are the two sides of a rule match, the same application up to what
-- the rule's variables stand for. 'Left' names a place where they do
-- not line up, 'Nothing' says the template does not mention @b@.
instantiation :: Id -> CoreExpr -> CoreExpr -> Maybe (Either String CoreExpr)
instantiation b template site = go (noCast template) (noCast site)
  where
    go t s
      | Var v <- t = if v == b then Just (Right (noCast s)) else Nothing
      | otherwise  =
          case (collectArgs t, collectArgs s) of
            ((Var f, targs), (Var g, sargs))
              | f == g -> firstJust [ go a a' | (a, a') <- zip (termArgs targs) (termArgs sargs) ]
            _ -> Just (Left (prettyExpr t))
    termArgs = filter (not . isTypeArg)
    firstJust = foldr (\x acc -> maybe acc Just x) Nothing

-- | The expression without the casts and ticks that wrap it.
noCast :: CoreExpr -> CoreExpr
noCast (Cast e _) = noCast e
noCast (Tick _ e) = noCast e
noCast e          = e

-- | What to add to the failure of a rule conditional on a law when the
-- reason is the dictionary: the expression does not have one the law
-- holds for. Empty otherwise.
missingDictionary :: PostlDef -> CoreExpr -> KernelM String
missingDictionary pstl site =
  do
    st <- get
    return $ case [ (law, b) | (method, b) <- pstl_conds pstl, law <- st_laws st, sameId method (law_method law) ] of
      ((law, b) : _)
        | Just (Right e) <- instantiation b (pstl_lhs pstl) site
        , Just (cls, _)  <- dictClassArgs (dropForAlls (exprType e))
        , cls == law_class law -> ""
        | otherwise ->
            "\nThe law `" ++ prettyString (law_method law) ++ "` is a property of the instances of `" ++
            prettyString (law_class law) ++ "`: it holds for a call made with a dictionary of that class (a constraint" ++
            " of the proof, or of the instance being proved), and at an instance whose proof of it was checked.\n"
      [] -> ""

---- POSTULATE REGISTRY
-- | Helper creating PostlDef
mkRulePstl :: HscEnv -> Id -> [CoreBndr] -> [(Id, Id)]
           -> CoreExpr -> CoreExpr -> Maybe PostlDef
mkRulePstl hscEnv pstl_id pstl_binds pstl_conds pstl_lhs pstl_rhs =
  case lhs_func of
        Var fid -> Just $ mkRuleHelper (getName fid) fid
        _       -> Nothing
  where
    (lhs_func, lhs_args) = collectArgs pstl_lhs
    mkRuleHelper lhs_f_name f_id =
      PostlDef pstl_id f_infoId rule pstl_lhs pstl_rhs pstl_conds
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
    (f_id, f_body)     <- getBodyByFuncId fn_id
    let (pstl_binds, _) = collectBinders f_body
        (assumed, left) = partition (isJust . hyp_law) (thmCtx thm)
    unless (null left) $
      throwError $
        "Internal error. The proof still depends on hypotheses that were not discharged." ++
        concat ["\n  " ++ prettyExpr (hyp_lhs h) ++ " = " ++ prettyExpr (hyp_rhs h) | h <- left] ++ "\n"
    -- a law may be assumed for a dictionary the declaration itself
    -- takes: the declaration's equation then holds wherever the law
    -- does for that dictionary ('pstl_conds')
    conds <- forM assumed $ \h ->
      do
        let b = hyp_binder h
        unless (any (sameId b) pstl_binds) $ throwError $
          "The proof uses a law for a dictionary that is not an argument of the declaration: " ++
          prettyString b ++ "\n  " ++ prettyExpr (hyp_lhs h) ++ " = " ++ prettyExpr (hyp_rhs h) ++ "\n"
        return (fromJust (hyp_law h), b)
    hscEnv             <- gets st_hscenv
    case mkRulePstl hscEnv f_id pstl_binds conds (thmLeft thm) (thmRight thm) of
      Nothing -> logMsg $ "Can't make postulate from `" ++ prettyString f_id ++
        "`.\n  Pstl_lhs must be of form (f e1 .. en) where f is not forall'd.\n"
      Just new_postl -> do
        logMsg $ "Made new postulate from: " ++ prettyString f_id ++ "\n"
        modify (\st -> st { st_postldefs = new_postl : st_postldefs st})


---- LAWS OF TYPE CLASSES
-- | The class a dictionary's type belongs to, with its type arguments;
-- for the type of a dictionary itself or of something producing one
-- (an instance dictionary, a superclass selector), under its arguments.
dictClassArgs :: Type -> Maybe (Class, [Type])
dictClassArgs = go . dropForAlls
  where
    go t
      | Just (tc, tys) <- splitTyConApp_maybe t
      , Just cls       <- tyConClass_maybe tc = Just (cls, tys)
      | Just (_, _, _, res) <- splitFunTy_maybe t = go res
      | otherwise = Nothing

-- | The class method whose default definition a binding is, if it is
-- one. The compiler marks a default method in no other way than by its
-- shape, so that is what is checked: the binding's first dictionary
-- binder is the dictionary of a class applied to exactly that class's
-- own type variables, and the binding's name ends with the name of a
-- method of that class. A method of an instance carries the instance's
-- own variables in its dictionaries, so it never passes.
defaultMethodOf :: Id -> [CoreBndr] -> Maybe Id
defaultMethodOf fn_id binds = do
  dict <- find isDictId binds
  (cls, tys) <- dictClassArgs (idType dict)
  guard (length tys == length (classTyVars cls)
         && and (zipWith eqType tys (map mkTyVarTy (classTyVars cls))))
  let occ = occNameString (getOccName fn_id)
      meth_occ m = occNameString (getOccName m)
  find (\m -> occ == "$dm" ++ meth_occ m || occ == "$c" ++ meth_occ m) (classMethods cls)

-- | Register the law stated by the default method @fn_id@ of a class:
-- @thm@ is the equation of its chain, and nothing proves it there. The
-- law is an axiom about the class dictionary, used where a dictionary
-- of the class is in scope and justified by every instance proving it
-- ('dischargeLaw'). So the statement must depend on the dictionary: an
-- equation that does not is not a property of the instances, and its
-- rule would fire at types the class says nothing about. The statement
-- becomes a rule under the method's name.
madeLaw :: Id -> Theorem -> KernelM LawDef
madeLaw fn_id thm =
  withScope "madeLaw" $
    do
      unless (null (thmCtx thm)) $
        throwError $
          "Internal error. A law must not depend on induction hypotheses." ++
          concat ["\n  " ++ prettyExpr (hyp_lhs h) ++ " = " ++ prettyExpr (hyp_rhs h) | h <- thmCtx thm] ++ "\n"
      (f_id, f_body) <- getBodyByFuncId fn_id
      let binds = fst (collectBinders f_body)
          dict  = find isDictId binds
          notALaw why = throwError $ "Not a law: `" ++ prettyString f_id ++ "` " ++ why ++ "\n"
      method <- maybe (notALaw "is not a default method of a class") return
                   (defaultMethodOf f_id binds)
      cls <- case dict >>= (dictClassArgs . idType) of
        Just (cls, _) -> return cls
        Nothing       -> notALaw "has no dictionary of a class among its arguments"
      let stmt_vars = exprFreeVars (thmLeft thm) `unionVarSet` exprFreeVars (thmRight thm)
      unless (maybe False (`elemVarSet` stmt_vars) dict) $
        throwError $
          "Law `" ++ prettyString method ++ "` of class " ++ prettyString cls ++
          " does not use the class dictionary, so it is not a property of its instances." ++
          "\n  " ++ prettyExpr (thmLeft thm) ++ "\n  ==\n  " ++ prettyExpr (thmRight thm) ++ "\n"
      hscEnv <- gets st_hscenv
      case mkRulePstl hscEnv method binds [(method, fromJust dict)] (thmLeft thm) (thmRight thm) of
        Nothing -> throwError $
          "Law `" ++ prettyString method ++ "` must state an equation between applications of a function." ++
          "\n  " ++ prettyExpr (thmLeft thm) ++ "\n  ==\n  " ++ prettyExpr (thmRight thm) ++ "\n"
        Just pstl -> do
          logMsg $ "Made law from: " ++ prettyString f_id ++ "\n"
          let law = LawDef
                { law_method = method, law_class = cls, law_binds = binds
                , law_dict = fromJust dict
                , law_lhs = thmLeft thm, law_rhs = thmRight thm, law_pstl = pstl }
          modify (\st -> st { st_laws = law : st_laws st })
          return law

-- | Position of the law's dictionary binder among its statement's.
lawDictIndex :: LawDef -> Int
lawDictIndex law = fromJust (elemIndex (law_dict law) (law_binds law))

-- | The law for the instance with dictionary @dfun@, under the leading
-- binders @binders@ of the method proving it. The class type variables
-- of the statement get the types of the instance and its dictionary
-- binder the instance's dictionary; the statement's own binders are
-- renamed onto @binders@ by position — first those of the dictionary
-- (the instance's type variables and its context), then the method's
-- own. @binders@ may stop short of the method's own value arguments:
-- the third component returns them, for a proof stated as an equation
-- of functions ('dischargeLaw' applies the proof to them).
lawGoal :: LawDef -> Id -> [Id] -> KernelM (CoreExpr, CoreExpr, [Id])
lawGoal law dfun binders =
  withScope "lawGoal" $
    do
      (_, d_body) <- getBodyByFuncId dfun
      let type_tvs = fst (splitForAllTyVars (idType dfun))
          d_binds  = fst (collectBinders d_body)
          -- a dictionary that is the method itself (a class with one
          -- method and no superclass) binds nothing: its type variables
          -- and context are then the proof's leading binders
          own      = if null d_binds
                       then take (length type_tvs + length (dictContext (idType dfun))) binders
                       else d_binds
          d_tvs    = filter isTyVar own
          d_dicts  = filter (not . isTyVar) own
          from     = own ++ drop (1 + lawDictIndex law) (law_binds law)
          taken    = take (length binders) from
          kind b   = (isTyVar b, isDictId b)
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
      -- the instance's types as written with the dictionary's own binders
      let cls_args = map (substTy (zipTvSubst type_tvs (map mkTyVarTy d_tvs))) tys
          inst = zip (classTyVars (law_class law)) (map Type cls_args)
                  ++ [(law_dict law,
                       mkCoreApps (Var dfun) (map (Type . mkTyVarTy) d_tvs ++ map Var d_dicts))]
          -- the statement onto the proof: its type variables become the
          -- proof's, its other binders the proof's
          rename = [ (b, if isTyVar b then Type (mkTyVarTy b') else Var b')
                   | (b, b') <- zip taken binders ]
          goal e = substVars rename (substVars inst e)
          describe e = "\n  " ++ prettyExpr e
      lhs <- normaliseLawGoal (goal (law_lhs law))
      rhs <- normaliseLawGoal (goal (law_rhs law))
      logMsg $ "Law `" ++ prettyString (law_method law) ++ "` for " ++ prettyString dfun ++ ":"
                 ++ describe lhs ++ "\n  ==" ++ describe rhs ++ "\n"
      return (lhs, rhs, drop (length binders) from)

-- | The constraints of a dictionary's type: what it takes before it
-- is the dictionary.
dictContext :: Type -> [Type]
dictContext = go . dropForAlls
  where
    go t
      | Just (_, _, arg, res) <- splitFunTy_maybe t = arg : go res
      | otherwise                                 = []

-- | The binders of the law's statement after its dictionary: the
-- method's own, which the method of an instance binds last.
lawOwnBinds :: LawDef -> [Id]
lawOwnBinds law = drop (1 + lawDictIndex law) (law_binds law)

-- | Record that the instance with dictionary @dfun@ proves the law by
-- the declaration @decl@: @thm@ must be exactly the law for that
-- instance ('lawGoal'), under the declaration's leading binders, with
-- no hypothesis left but laws — and those only for the dictionaries of
-- the instance's own context, which is what makes the law for all
-- instances follow from the instances proving it. The theorem is built
-- by the caller; the kernel checks what it states before the instance
-- counts as discharged.
dischargeLaw :: LawDef -> Id -> Id -> Theorem -> KernelM ()
dischargeLaw law dfun decl thm =
  withScope "dischargeLaw" $
    do
      (_, body) <- getBodyByFuncId decl
      let binders = fst (collectBinders body)
          (assumed, left) = partition (isJust . hyp_law) (thmCtx thm)
          stray = [ h | h <- assumed, not (any (sameId (hyp_binder h)) binders) ]
      unless (null left && null stray) $ throwError $
        "Internal error. The proof of a law depends on hypotheses it may not assume.\n" ++
        concat ["\n  " ++ prettyExpr (hyp_lhs h) ++ " = " ++ prettyExpr (hyp_rhs h) | h <- left ++ stray] ++ "\n"
      (l, r, extra) <- lawGoal law dfun binders
      unless (null extra) $ throwError $
        "Internal error. The proof of a law leaves its arguments unapplied: " ++
        unwords (map prettyString extra) ++ "\n"
      unless (alphaEq l (thmLeft thm) && alphaEq r (thmRight thm)) $
        throwError $
          "The proof proves other endpoints than the law for this instance." ++
          "\n  expected: " ++ prettyExpr l ++ "\n       ==: " ++ prettyExpr r ++
          "\n  proved:   " ++ prettyExpr (thmLeft thm) ++ "\n       ==: " ++ prettyExpr (thmRight thm) ++ "\n"
      logMsg $ "Discharged law `" ++ prettyString (law_method law) ++ "` for " ++ prettyString dfun ++ ".\n"
      modify (\st -> st { st_lawinsts = (dfun, law_method law, decl) : st_lawinsts st })

-- | The rules to use the law stated by @method@ by: its own, which
-- fires where a dictionary of its class is in scope, then for every
-- instance that proved it the rule made of that proof, which fires at
-- the instance.
lawRules :: Id -> KernelM [PostlDef]
lawRules method =
  do
    st <- get
    let proved = [ decl | (_, m, decl) <- st_lawinsts st, sameId m method ]
    case [ law | law <- st_laws st, sameId (law_method law) method ] of
      (law : _) -> return (law_pstl law : [ pstl | pstl <- st_postldefs st, any (`sameId` pstl_id pstl) proved ])
      []        -> return []

-- | The instances that do not prove every law of their class: the
-- dictionary of the instance with the law it leaves open. Every
-- instance dictionary of the program counts, whichever module declares
-- it, and so does one of another module whose dictionary the program
-- uses: its proof is out of the checker's reach.
undischargedLaws :: KernelM [(Id, LawDef)]
undischargedLaws =
  do
    st <- get
    let same a b      = getUnique a == getUnique b
        defined       = map fst (st_funcdefs st ++ st_base_defs st)
        -- the instance dictionaries used from other modules
        foreign_dfuns = nubBy same
          [ v | (_, body) <- st_funcdefs st, v <- exprVars body
          , isDFunId v, not (any (same v) defined) ]
        dfuns = filter isDFunId defined ++ foreign_dfuns
    return [ (dfun, law)
           | dfun <- dfuns
           , Just (cls, _) <- [dictClassArgs (dropForAlls (idType dfun))]
           , law <- st_laws st
           , law_class law == cls
           , not (any (\(d, m, _) -> same d dfun && same m (law_method law)) (st_lawinsts st)) ]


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
