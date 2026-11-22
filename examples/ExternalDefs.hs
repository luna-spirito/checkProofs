{-# LANGUAGE TemplateHaskellQuotes #-}
module ExternalDefs where

import ProofBase
import Tactic qualified as T

-- | Unfold a definition from an installed package (here @Prelude.not@),
-- not from this module or its home imports.
notFalse :: Bool
notFalse =
     not False      --. T.def 'not
 === True           --. T.qed
