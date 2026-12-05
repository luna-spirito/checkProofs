{-# LANGUAGE TemplateHaskellQuotes #-}
module ProofsInductionFailure where

import ProofBase
import Tactic qualified as T
import Prelude hiding ((.), id, ($), const, flip, map)

map :: (a -> b) -> [a] -> [b]
map _ []     = []
map f (x:xs) = f x : map f xs

-- No induction frame is open at the top level of a chain.
recOutside :: [a] -> [a]
recOutside a =
     map id a --. T.rec
 === a

-- The frame closes with its branch: after the case line no hypothesis
-- is in scope.
recAfterCase :: Maybe a -> Maybe a
recAfterCase m =
     m
 === case m of
       Nothing -> Nothing === Nothing
       Just x  -> Just x  === Just x
 === m --. T.rec
 === id m

-- Nested patterns are rejected without building an induction plan.
nestedPattern :: [a] -> [a]
nestedPattern a =
     map id a
 === case a of
       [] ->
            map id [] --. T.def 'map
         === []
       x:y:zs ->
            map id (x:y:zs)             --. T.def 'map
         === id x : map id (y:zs)       --. T.rec
         === x : map id (y:zs)          --. T.def 'id
         === x : y : zs
 === a

-- Nested recursion is rejected: a recursive occurrence inside [Rose a]
-- is not a direct field, so no induction plan is built.
data Rose a = Rose a [Rose a]

mapRose :: (a -> b) -> Rose a -> Rose b
mapRose f (Rose x rs) = Rose (f x) (map (mapRose f) rs)

roseId :: Rose a -> Rose a
roseId r =
     mapRose id r
 === case r of
       Rose x rs ->
            mapRose id (Rose x rs)            --. T.def 'mapRose
         === Rose (id x) (map (mapRose id) rs) --. T.rec
         === Rose x rs
 === r
