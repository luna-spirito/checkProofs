{-# LANGUAGE FlexibleContexts #-}

-- | Internal kernel types. Not exposed to clients of @Kernel@.
module Kernel.Types where

import GHC.Core
import GHC.Core.Class (Class)
import GHC.Plugins hiding (getModule, appPrec)

import Control.Monad.Except (ExceptT)
import Control.Monad.State.Lazy (StateT)

import Log (LogNode(..))

type FuncDef = (Id, CoreExpr)

data PostlDef = PostlDef
  { pstl_id :: Id
  , pstl_fid :: Id
  , pstl_rule :: CoreRule
  , pstl_lhs :: CoreExpr
  , pstl_rhs :: CoreExpr
  , pstl_conds :: [(Id, Id)]
  }

instance Outputable PostlDef where
  ppr p =
    text "PostlDef"
      $$ nest 2 (text "id:" <+> ppr (pstl_id p)
             $$ text "fid:" <+> ppr (pstl_fid p)
             $$ text "rule:" <+> ppr (pstl_rule p))

data LawDef = LawDef
  { law_method :: Id
  , law_class :: Class
  , law_binds :: [CoreBndr]
  , law_dict :: Id
  , law_lhs :: CoreExpr
  , law_rhs :: CoreExpr
  , law_pstl :: PostlDef
  }

data Hyp = Hyp
  { hyp_binder :: Id
  , hyp_lhs :: CoreExpr
  , hyp_rhs :: CoreExpr
  , hyp_law :: Maybe Id
  }

data CaseProposal = CaseProposal
  { ca_case :: CoreExpr
  , ca_lhs :: CoreExpr
  , ca_rhs :: CoreExpr
  }

data IndCase = IndCase
  { ic_var :: Id
  , ic_case :: CoreExpr
  , ic_lhs :: CoreExpr
  , ic_rhs :: CoreExpr
  , ic_branches :: [[Hyp]]
  }

data InductionPlan = InductionPlan
  { ip_main :: IndCase
  , ip_others :: [IndCase]
  }

data KernelST = KernelST
  { st_funcdefs :: [FuncDef]
  , st_base_defs :: [FuncDef]
  , st_postldefs :: [PostlDef]
  , st_laws :: [LawDef]
  , st_lawinsts :: [(Id, Id, Id)]
  , st_hscenv :: HscEnv
  , ks_log :: [LogNode]
  , ks_frames :: [(String, [LogNode])]
  , st_hyps :: [[Hyp]]
  }

type KernelM = ExceptT String (StateT KernelST IO)

data Ctx = Hole
  | CAppF Ctx CoreExpr
  | CAppA CoreExpr Ctx
  | CLam Id Ctx
  | CCast Coercion Ctx
  | CCaseScrut Id Type [CoreAlt] Ctx
  | CCaseAlt CoreExpr Id Type [CoreAlt] AltCon [Id] [CoreAlt] Ctx

data Pf
  = DefAt Ctx Id [CoreExpr]
  | RuleAt Ctx CoreExpr PostlDef
  | InstAt Ctx CoreExpr
  | EtaAt Ctx CoreExpr
  | ExtRuleAt Ctx CoreExpr PostlDef
  | HypAt Ctx CoreExpr Hyp

data Theorem = Theorem
  { thmLeft :: CoreExpr
  , thmRight :: CoreExpr
  , thmCtx :: [Hyp]
  }
