{-# LANGUAGE TemplateHaskellQuotes #-}
module ProofDefs where

import ProofBase
import Tactic qualified as T

-- Definitions shared by the proof modules: they live in this module
-- (not in the checked one) to exercise unfolding of imported definitions.

comp :: (b -> c) -> (a -> b) -> a -> c
comp f g = \x -> f (g x)

id' :: a -> a
id' x = x

-- a proved lemma, fired from other modules by T.prop
compIdNeutral :: (a -> b) -> a -> b
compIdNeutral f =
     (comp id' f)     --. T.def 'comp
 === (\x -> id' (f x))  --. T.def 'id'
 === (\x -> f x)        --. T.eta
 === f                  --. T.qed
