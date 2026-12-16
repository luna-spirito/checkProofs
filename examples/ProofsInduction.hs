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

app :: [a] -> [a] -> [a]
app [] ys         = ys
app (x:xs) ys     = x : app xs ys

-- A case line inside a branch: the inner split is checked on its own,
-- here as an induction over the second parameter, with its own
-- hypothesis @T.rec@ uses in the @y:ys@ branch.
mapIdApp :: [a] -> [a] -> [a]
mapIdApp p q =
     map id (app p q)
 === case p of
      [] ->
           map id (app [] q)             --. T.def 'app
        === map id q
        === case q of
             []    -> map id []          --. T.def 'map
                 === []
             y:ys  -> map id (y:ys)      --. T.def 'map
                 === id y : map id ys    --. T.def 'id
                 === y : map id ys       --. T.rec
                 === y : ys
        === q                         --. T.reversed (T.def 'app)
        === app [] q
      x:xs ->
           map id (app (x:xs) q)         --. T.def 'app
        === map id (x : app xs q)        --. T.def 'map
        === id x : map id (app xs q)     --. T.def 'id
        === x : map id (app xs q)        --. T.rec
        === x : app xs q                 --. T.reversed (T.def 'app)
        === app (x:xs) q
 === app p q

-- A case line inside a line: the split happens in one component of a
-- pair, the rest of the line is untouched.
pairId :: [a] -> [b] -> ([a], [b])
pairId p q =
     (map id p, map id q)
 === (map id p, case q of
       []   -> map id []          --. T.def 'map
           === []
       y:ys -> map id (y:ys)     --. T.def 'map
           === id y : map id ys     --. T.def 'id
           === y : map id ys        --. T.rec
           === y : ys)
 === (map id p, q)               --. T.prop 'mapIdEqId
 === (p, q)

-- Nested recursion: the nested field `rs` gets its hypothesis from the
-- `case` on it inside the branch, at the position of the field. The
-- branches of that nested `case` prove the same goal for the nested
-- type, in the same induction.
data Rose a = Rose a [Rose a]

mapRose :: (a -> b) -> Rose a -> Rose b
mapRose f (Rose x rs) = Rose (f x) (map (mapRose f) rs)

roseId :: Rose a -> Rose a
roseId r =
     mapRose id r
 === case r of
      Rose x rs ->
           mapRose id (Rose x rs)                        --. T.def 'mapRose
        === Rose (id x) (map (mapRose id) rs)
        === Rose (id x) (case rs of
             []   -> map (mapRose id) []                 --. T.def 'map
                 === []
             y:ys -> map (mapRose id) (y:ys)             --. T.def 'map
                 === mapRose id y : map (mapRose id) ys  --. T.rec
                 === y : map (mapRose id) ys             --. T.rec
                 === y : ys)
        === Rose (id x) rs                               --. T.def 'id
        === Rose x rs
 === r

idMapId :: [a] -> [a]
idMapId xs =
      id (map id xs)           --. T.def 'id
  === map id xs
  === case xs of
          [] ->
                map id []      --. T.def 'map
            === []
          x:xs ->
                map id (x:xs)  --. T.def 'map
            === id x:map id xs --. T.def 'id
            === x:map id xs    --. T.rec
            === x:xs
  === xs                       --. T.reversed (T.def 'id)
  === id xs
