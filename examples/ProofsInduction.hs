{-# LANGUAGE TemplateHaskellQuotes #-}
module ProofsInduction where

import ProofBase
import Tactic qualified as T
import Prelude hiding ((.), id, ($), const, flip, map)

map :: (a -> b) -> [a] -> [b]
map _ []     = []
map f (x:xs) = f x : map f xs

data Tree a = Leaf a | Node (Tree a) (Tree a)

mapTree :: (a -> b) -> Tree a -> Tree b
mapTree f (Leaf x)   = Leaf (f x)
mapTree f (Node l r) = Node (mapTree f l) (mapTree f r)

mapIdEqId :: [a] -> [a]
mapIdEqId a =
     map id a
 === case a of
       [] ->
            map id []       --. T.def 'map
         === []
       x:xs ->
            map id (x:xs)        --. T.def 'map
         === (id x) : map id xs  --. T.rec
         === (id x) : xs         --. T.def 'id
         === x : xs
 === a

mapComp :: (b -> c) -> (a -> b) -> [a] -> [c]
mapComp f g list =
     map (f . g) list
 === case list of
       [] ->
            map (f . g) []                 --. T.def 'map
         === []                            --. T.reversed (T.def 'map)
         === map f []                      --. T.reversed (T.def 'map)
         === map f (map g [])
       x:xs ->
            map (f . g) (x:xs)              --. T.def 'map
         === (f . g) x : map (f . g) xs     --. T.def '(.)
         === f (g x) : map (f . g) xs       --. T.rec
         === f (g x) : map f (map g xs)     --. T.reversed (T.def 'map)
         === map f (g x : map g xs)         --. T.reversed (T.def 'map)
         === map f (map g (x:xs))
 === map f (map g list)

-- The theorem proved by induction is registered as a lemma.
mapIdTwice :: [a] -> [a]
mapIdTwice a =
     map id (map id a) --. T.prop 'mapIdEqId
 === map id a          --. T.prop 'mapIdEqId
 === a

mapTreeId :: Tree a -> Tree a
mapTreeId t =
     mapTree id t
 === case t of
       Leaf x ->
            mapTree id (Leaf x)      --. T.def 'mapTree
         === Leaf (id x)              --. T.def 'id
         === Leaf x
       Node l r ->
            mapTree id (Node l r)         --. T.def 'mapTree
         === Node (mapTree id l) (mapTree id r) --. T.rec
         === Node l (mapTree id r)              --. T.recNamed "r"
         === Node l r
 === t

-- A case on a parameter of a non-recursive type: no hypothesis is
-- built and the ordinary case-split fallback is used.
maybeEq :: Maybe a -> Maybe a
maybeEq m =
     m
 === case m of
       Nothing -> Nothing === Nothing
       Just x  -> Just x  === Just x
 === m

-- A plain case split on a recursive type: hypotheses are available
-- but need not be used.
listEq :: [a] -> [a]
listEq a =
     a
 === case a of
       []    -> []    === []
       x:xs  -> x:xs  === x:xs
 === a

