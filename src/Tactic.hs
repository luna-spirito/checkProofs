{-|
Module      : Tactic
Description : API for user-defined proof tactics
License     : MIT

A proof module may define its own tactics: top-level values of type
'Tactic', compiled together with the module. The checker loads them
from the compiled module (see "CheckProofs") and applies them to the
conversion they annotate. A tactic can only build theorems through the
kernel API re-exported here, so a buggy or malicious tactic can fail a
proof but never prove a false equation.
-}
module Tactic
  ( -- * The tactic type
    Tactic
  , asTactic
    -- * Kernel API
  , KernelM
  , logMsg
  , Theorem
  , thmLeft
  , thmRight
  , kernelStep
  , kernelBeta
  , postThm
  , transThm
  , symThm
  , Pf(..)
  , Ctx(..)
  , alphaEq
    -- * Combinators
  , attempt
  ) where

import GHC.Core (CoreExpr)
import Control.Monad.Except (catchError)

import Kernel
    ( KernelM, logMsg, Theorem, thmLeft, thmRight
    , kernelStep, kernelBeta, postThm, transThm, symThm
    , Pf(..), Ctx(..), alphaEq )

-- | A user tactic: given the rewritten line and the line it must
-- become, either build a theorem for exactly this equation, fail with
-- an error message, or give up by returning 'Nothing'.
type Tactic = CoreExpr -> CoreExpr -> KernelM (Maybe Theorem)

-- | Identity on tactics. The checker loads a user tactic by compiling
-- the expression @asTactic name@, so a value of any other type is a
-- load-time type error instead of a crash.
asTactic :: Tactic -> Tactic
asTactic t = t

-- | Run a kernel proof step, turning its failure into "no proof".
attempt :: KernelM Theorem -> KernelM (Maybe Theorem)
attempt ma = (Just <$> ma) `catchError` \_ -> return Nothing
