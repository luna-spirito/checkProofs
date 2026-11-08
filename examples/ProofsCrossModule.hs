{-# LANGUAGE TemplateHaskellQuotes #-}
module ProofsCrossModule where

import ProofBase
import Tactic qualified as T
import ProofDefs (comp, id', compIdNeutral)

-- T.def unfolds definitions imported from another module
compIdNeutralHere :: (a -> b) -> a -> b
compIdNeutralHere f =
     (comp id' f)     --. T.def 'comp
 === (\x -> id' (f x))  --. T.def 'id'
 === (\x -> f x)        --. T.eta
 === f                  --. T.qed

-- T.prop fires a lemma proved in another module
propCompIdNeutral :: (a -> b) -> a -> b
propCompIdNeutral f =
     (comp id' f)     --. T.prop 'compIdNeutral
 === f               --. T.qed
