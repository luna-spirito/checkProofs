{-# LANGUAGE FlexibleContexts #-}

-- | Trusted core of the equational reasoning checker.
--
-- The kernel owns the proof state, the abstract judgment 'Theorem', the
-- axiom\/rule registries and the checks that turn proposed steps into
-- theorems. Site selection, proof search, tactic execution and rendering
-- live outside it. Abstract types are constructed only by the API below.
module Kernel
  ( -- * State and monad
    KernelST(..)
  , KernelM
  , logMsg
  , withScope
    -- * Judgments
  , Theorem
  , thmLeft
  , thmRight
    -- * Steps and theorem constructors
  , Pf(..)
  , kernelStep
  , kernelBeta
  , kernelEvidence
  , postThm
  , transThm
  , symThm
  , congrThm
  , casesThm
    -- * Induction
  , InductionPlan
  , ipVar
  , ipBranchIhs
  , ipOthers
  , CaseProposal(..)
  , IndCase
  , icCase
  , icBranchIhs
  , caseHyp
  , Hyp
  , hypLhs
  , hypBinderName
  , indPlan
  , indThm
  , currentHyps
  , pushHyps
  , popHyps
    -- * Case splits and substitution
  , caseSplitLeaves
  , substVars
    -- * Rewrite contexts
  , Ctx(..)
  , plugCtx
  , mapCtxExprs
  , alphaEq
  , alphaEqWithEnv
    -- * Rendering
  , prettyString
  , prettyExpr
    -- * Services and registry
  , madePostulate
  , inlineLets
  , getStrById
  , PostlDef
  , pstl_id
  , pstl_fid
  , FuncDef
    -- * Laws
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

import CorePretty (prettyExpr, prettyString)
import Kernel.Cases (caseSplitLeaves, casesThm, indPlan, indThm)
import Kernel.Core (caseHyp, congrThm, currentHyps, getStrById, hypBinderName
                   , hypLhs, icBranchIhs, icCase, ipBranchIhs, ipOthers
                   , ipVar, logMsg, mapCtxExprs, plugCtx, popHyps, postThm
                   , pushHyps, symThm, transThm, withScope)
import Kernel.Laws (defaultMethodOf, dischargeLaw, lawClass, lawGoal, lawId
                   , lawOwnBinds, lawPstl, lawRules, madeLaw, undischargedLaws)
import Kernel.Rules (inlineLets, madePostulate)
import Kernel.Step (kernelBeta, kernelEvidence, kernelStep)
import Kernel.Syntax (alphaEq, alphaEqWithEnv, dictClassArgs, substVars)
import Kernel.Types (CaseProposal(..), Ctx(..), FuncDef, Hyp, IndCase
                    , InductionPlan, KernelM, KernelST(..), LawDef, Pf(..)
                    , PostlDef, Theorem, pstl_fid, pstl_id, thmLeft, thmRight)
