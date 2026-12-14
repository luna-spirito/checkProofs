{-|
Module      : AstInfo
Description : Tactic-layer data: decoded conversions and report types.
License     : MIT
-}
module AstInfo
  ( NameRef(..)
  , nameMatchesId
  , nameRefFromCore
  , annNameRefs
  , Conversion(..)
  , Split(..)
  , convrSteps
  , DeclConversions
  , DeclReport(..)
  , Report
  ) where

import GHC.Core ( CoreExpr, Expr ( App, Var, Lit ) )
import GHC.Types.Literal ( Literal ( LitString ) )
import GHC.Types.Id ( Id )
import GHC.Plugins ( idName, getOccName, occNameString, nameModule_maybe
                   , moduleName, moduleNameString, moduleUnit, unitString )
import qualified Data.ByteString.Char8 as BS8
import Data.Generics.Uniplate.Data (universe)
import Data.Maybe (mapMaybe)
import Kernel (Ctx(..))

-- | Name of a tactic target, decoded from its desugared TH quote.
-- Occurrence name is always present; module and package only when
-- the quote carried them (plain 'x quotes always do).
data NameRef = NameRef
  { nrOcc :: String,
    nrMod :: Maybe String,
    nrPkg :: Maybe String
  }

instance Show NameRef where
  show (NameRef occ mmod _) = maybe "" (++ ".") mmod ++ occ

-- | Does a decoded 'NameRef' denote this 'Id'?
--
-- Occurrence names must be equal; when both sides carry a module,
-- module and package must agree too.
nameMatchesId :: NameRef -> Id -> Bool
nameMatchesId NameRef{ nrOcc = occ, nrMod = mmod, nrPkg = mpkg } var =
  occ == occNameString (getOccName var)
  && case (mmod, nameModule_maybe (idName var)) of
       (Just ref_mod, Just id_mod) ->
         ref_mod == moduleNameString (moduleName id_mod)
         && maybe True (\pkg -> pkg == unitString (moduleUnit id_mod)) mpkg
       _ -> True

-- | Recover a quoted name from its desugared TH quote in Core:
-- @mkNameG_v \"pkg\" \"module\" \"occname\"@, if the expression is one.
nameRefFromCore :: CoreExpr -> Maybe NameRef
nameRefFromCore name_expr =
  case name_expr of
    App (App (App (Var v) (App _ (Lit (LitString pkg))))
                (App _ (Lit (LitString modul))))
                (App _ (Lit (LitString occ)))
      | occNameString (getOccName v) == "mkNameG_v" ->
          Just NameRef { nrOcc = BS8.unpack occ
                       , nrMod = Just (BS8.unpack modul)
                       , nrPkg = Just (BS8.unpack pkg) }
    _ -> Nothing

-- | All quoted names appearing anywhere in an annotation expression.
annNameRefs :: CoreExpr -> [NameRef]
annNameRefs = mapMaybe nameRefFromCore . universe

-- | Represents a conversion between two Core expressions.
--
-- The conversion stores:
--
-- * the left-hand side expression
-- * the right-hand side expression
-- * the tactic annotation, if the chain line carried one: the
-- desugared Core expression of type 'Tactic.Tactic' that
-- 'CheckProofs' compiles and runs.  @Nothing@ marks a bare @a === b@
-- step, proved by the trusted normalizer.
data Conversion = Conversion {
  -- | Left-hand side expression.
  cn_lhs  :: CoreExpr,

  -- | Right-hand side expression.
  cn_rhs  :: CoreExpr,

  -- | Tactic annotation: desugared expression of type @Tactic@.
  cn_ann  :: Maybe CoreExpr,

  -- | @Just sp@ marks a case-split step: the conversion connects the
  -- lines on both sides of a bare case line. The case sits at one
  -- position of the lines ('sp_ctx'), which may be the whole line.
  -- The split is proved at that position by 'Kernel.casesThm' (or
  -- 'Kernel.indThm'), which verifies the split's coverage and that
  -- every branch proves the substitution instance of 'sp_lhs' and
  -- 'sp_rhs', and lifted to the whole lines by 'Kernel.congrThm'.
  cn_split :: Maybe Split
}

-- | A case line of a chain: the case expression, the position it
-- occupies in the lines around it and the per-leaf branch chains.
data Split = Split {
  -- | The case expression.
  sp_case :: CoreExpr,

  -- | The position of the case expression in the lines: the case line
  -- is @plugCtx sp_ctx sp_case@ ('Hole': the whole line).
  sp_ctx :: Ctx,

  -- | The lines before and after the case line, at that position:
  -- @plugCtx sp_ctx sp_lhs@ and @plugCtx sp_ctx sp_rhs@ are the lines
  -- themselves.
  sp_lhs, sp_rhs :: CoreExpr,

  -- | The per-leaf branch chains, each line already substituted along
  -- its tree-path commitments (the split's kernel service computes
  -- the expected endpoints with the very same substitution).
  sp_branches :: [[Conversion]]
}

-- | The conversion and, for a case split, every branch step (a split
-- inside a branch included): the conversions whose annotations the
-- checker must load.
convrSteps :: Conversion -> [Conversion]
convrSteps c = c : concat [ concatMap convrSteps br
                          | Just sp <- [cn_split c], br <- sp_branches sp ]

-- | All conversions associated with a declaration identifier.
--
-- The 'Id' identifies the declaration, while the list contains all
-- conversions known for that declaration.
type DeclConversions = (Id, [Conversion])

-- | Minimal report entry for one checked declaration.
data DeclReport = DeclReport
  { -- | The declaration identifier.
    dr_name  :: Id,

    -- | The arguments of the definition: the leading value-lambda
    -- binders, dictionary binders omitted.
    dr_args  :: [Id],

    -- | @(first, final)@ form of every proof chain; a declaration
    -- defined by pattern matching may have one chain per clause.
    dr_forms :: [(CoreExpr, CoreExpr)],

    -- | The title of the entry in place of the compiler-generated
    -- @name arguments :: type@: for a method proving a law of a class
    -- instance, the law with the instance it proves it for, e.g.
    -- @functorId xs [FunctorL Maybe] :: Maybe a -> Maybe a@. 'Nothing'
    -- for an ordinary declaration.
    dr_owner :: Maybe String,

    -- | The entry states a law of a type class: assumed there and to
    -- be proved by every instance of the class, not itself a proof.
    dr_law   :: Bool,

    -- | Failure reason, when the proof failed.
    dr_error :: Maybe String
    }

-- | Final checker report: one entry per checked declaration,
-- dependencies first (see "SortDecls").
type Report = [DeclReport]
