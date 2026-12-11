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

-- A nested recursive field gets its hypothesis from a nested case on
-- it: without such a case there is nothing to use.
data Rose a = Rose a [Rose a]

mapRose :: (a -> b) -> Rose a -> Rose b
mapRose f (Rose x rs) = Rose (f x) (map (mapRose f) rs)

roseIdNoNestedCase :: Rose a -> Rose a
roseIdNoNestedCase r =
     mapRose id r
 === case r of
      Rose x rs ->
           mapRose id (Rose x rs)                 --. T.def 'mapRose
        === Rose (id x) (map (mapRose id) rs)     --. T.def 'id
        === Rose x (map (mapRose id) rs)          --. T.rec
        === Rose x rs
 === r

-- The branches of the nested case must prove the goal of the nested
-- field, not another equality.
roseWrongMotive :: Rose a -> Rose a
roseWrongMotive r =
     mapRose id r
 === case r of
      Rose x rs ->
           mapRose id (Rose x rs)                        --. T.def 'mapRose
        === Rose (id x) (map (mapRose id) rs)
        === Rose (id x) (case rs of
             []   -> []
                 === []
             y:ys -> y : ys
                 === y : ys)
        === Rose (id x) rs                               --. T.def 'id
        === Rose x rs
 === r

data Opt a = None | Some a

mapOpt :: (a -> b) -> Opt a -> Opt b
mapOpt _ None     = None
mapOpt f (Some j) = Some (f j)

data Rose2 a = Bud | Rose2 a (Rose2 a) (Opt (Rose2 a))

mapRose2 :: (a -> b) -> Rose2 a -> Rose2 b
mapRose2 _ Bud           = Bud
mapRose2 f (Rose2 x t o) = Rose2 (f x) (mapRose2 f t) (mapOpt (mapRose2 f) o)

-- A branch of the nested case is given its own hypotheses only: the one
-- of the enclosing branch is not available in it. Here it is used (and
-- the line is restored, so that the endpoints are the right ones).
rose2Steal :: Rose2 a -> Rose2 a
rose2Steal r =
     mapRose2 id r
 === case r of
      Bud ->
           mapRose2 id Bud                              --. T.def 'mapRose2
        === Bud
      Rose2 x t o ->
           mapRose2 id (Rose2 x t o)                    --. T.def 'mapRose2
        === Rose2 (id x) (mapRose2 id t) (mapOpt (mapRose2 id) o)   --. T.def 'id
        === Rose2 x (mapRose2 id t) (mapOpt (mapRose2 id) o)
        === case o of
             None   -> Rose2 x (mapRose2 id t) (mapOpt (mapRose2 id) None)      --. T.def 'mapOpt
                 === Rose2 x (mapRose2 id t) None
             Some j -> Rose2 x (mapRose2 id t) (mapOpt (mapRose2 id) (Some j))  --. T.def 'mapOpt
                 === Rose2 x (mapRose2 id t) (Some (mapRose2 id j))             --. T.recNamed "t"
                 === Rose2 x t (Some (mapRose2 id j))                            --. T.reversed (T.recNamed "t")
                 === Rose2 x (mapRose2 id t) (Some (mapRose2 id j))             --. T.recNamed "j"
                 === Rose2 x (mapRose2 id t) (Some j)
        === Rose2 x (mapRose2 id t) o                   --. T.recNamed "t"
        === Rose2 x t o
 === r
