 {-# LANGUAGE InstanceSigs #-}
{-# LANGUAGE TemplateHaskellQuotes #-}
module ProofsMonoidal where

import ProofBase
import Tactic qualified as T
-- import Compose (composeAssoc, composeLeftNeutral)  -- Нужно только для пруфчекенга, живет в комментариях
-- import ProofsFunctor
import ProofsApplicative (f1, f2, a0, a1, a2, a3, a4, Functor(..), Applicative(..))

import Control.Applicative (ZipList(..))
import Prelude hiding ((.), id, ($), const, flip, fst, snd, uncurry, Functor(..), Applicative(..))


--------
fst :: (a, b) -> a
fst (a,_) = a

snd :: (a, b) -> b
snd (_,b) = b

uncurry :: (a -> b -> c) -> (a, b) -> c
uncurry f p                 =  f (fst p) (snd p)
--------

-- Functor из ProofsApplicative (остальные типы — инстансы самого ProofsApplicative)
instance Functor [] where
  fmap = map

instance Functor ZipList where
  fmap f (ZipList xs) = ZipList (map f xs)

instance Monoid w => Functor ((,) w) where
  fmap g (x, y) = (x, g y)



infixl 4 *&*
class Functor f => Monoidal f where
  unit  :: f ()                  -- оборачиваем что-то неинтересное
  (*&*) :: f a -> f b -> f (a,b) -- контейнер пар из пары контейнеров

instance Monoidal [] where
  unit :: [()]
  unit = [()]
  (*&*) :: [a] -> [b] -> [(a, b)]
  --xs *&* ys = [ (x,y) | x <- xs, y <- ys ]
  as *&* bs = concat (map (\a -> map (\b -> (a,b)) bs) as) -- Так лучше доказывать законы, если соберемся
{-
GHCi> [1,2] *&* [3,4,5]
[(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)]
-}

  
instance Monoidal ZipList where
  unit :: ZipList ()
  unit = ZipList (repeat ())
  (*&*) :: ZipList a -> ZipList b -> ZipList (a, b)
  ZipList xs *&* ZipList ys = ZipList (zip xs ys)

{-
GHCi> getZipList $ ZipList [1,2] *&* ZipList [3,4,5]
[(1,3),(2,4)]
-}  

instance Monoidal Maybe where
  unit :: Maybe ()
  unit = Just ()
  (*&*) :: Maybe a -> Maybe b -> Maybe (a, b)
  Just x *&* Just y = Just (x,y)
  _      *&* _      = Nothing

{-
GHCi> Just 3 *&* Just 5
Just (3,5)
GHCi> Just 3 *&* Nothing
Nothing
-}

instance Monoidal (Either e) where
  unit :: Either e ()
  unit = Right ()
  
  (*&*) :: Either e a -> Either e b -> Either e (a,b)
  Right x *&* v = fmap ((,) x) v
  Left e  *&* _       = Left e

{-
GHCi> Right 3 *&* Right 5
Right (3,5)
GHCi> Right 3 *&* Left 'B'
Left 'B'
GHCi> Left 'A' *&* Left 'B'
Left 'A'
-}

instance Monoid w => Monoidal ((,) w) where
  unit :: (w,())
  unit = (mempty,())

  (*&*) :: (w,a) -> (w,b) -> (w,(a,b))
  (u,x) *&* (v,y) = (u `mappend` v, (x,y))

{-
GHCi> ("This is ",3) *&* ("a pair!",5)
("This is a pair!",(3,5))
-}

instance Monoidal ((->) e) where
  unit :: e -> ()
  unit = \_ -> ()

  (*&*) :: (e -> a) -> (e -> b) -> e -> (a,b)
  f *&* g = \e -> (f e, g e)

{-
GHCi> (^2) *&* (*2) $ 5
(25,10)
-}

{- BBBBBB 
instance Monoidal (State s) where
  unit :: State s ()
  unit = State $ \s -> (s,())

  (*&*) :: State s a -> State s b -> State s (a,b)
  (State ha) *&* (State hb) = State $ 
    \s -> let (s' , a) = ha s
              (s'', b) = hb s'
          in (s'', (a, b))
BBBBBBB-}

{-
ghci> testS = State (\s -> (s+1,10*s))
ghci> runState testS 6 
(7,60)
ghci> runState (testS *&* testS) 6 
(8,(60,70))
-}


--------------------------------------------------------
{-
ЗАКОНЫ Monoidal
-- (1) Left identity
snd <$> (unit *&* bs) = bs

-- (2) Right identity
fst <$> (as *&* unit) = as 

unit - "безэффектен".
-}
ml1 :: Monoidal f => f b -> f b
ml1 bs =  
     fmap snd (unit *&* bs) --. T.postulate
 === bs                     --. T.qed

ml2 :: Monoidal f => f a -> f a
ml2 as =
     fmap fst (as *&* unit) --. T.postulate
 === as                     --. T.qed

---------------
r2l :: (a, (b, c)) -> ((a, b), c)
r2l (x, (y, z)) = ((x, y), z)

l2r :: ((a, b), c) -> (a, (b, c))
l2r ((x, y), z) = (x, (y, z))

{-
Пара таких функций задает изоморфизм между типами (a, (b, c)) и ((a, b), c):
r2l . l2r = id :: ((a, b), c) -> ((a, b), c)
l2r . r2l = id :: (a, (b, c)) -> (a, (b, c))
-}
isoTriple ::((a,b),c) -> ((a,b),c) 
isoTriple = 
    (r2l . l2r)                                     --. T.reversed (T.eta)
 === (\((a,b),c) -> (r2l . l2r) ((a,b),c))         --. T.def '(.)
 === (\((a,b),c) -> (\x -> r2l (l2r x)) ((a,b),c)) --. T.beta
 === (\((a,b),c) -> r2l (l2r ((a,b),c)))           --. T.def 'l2r
 === (\((a,b),c) -> r2l (a,(b,c)))                 --. T.def 'r2l
 === (\((a,b),c) -> ((a,b),c))                     --. T.reversed (T.def 'id)
 === (\((a,b),c) -> id ((a,b),c))                  --. T.eta
 === id                                            --. T.qed

isoTriple' :: (a,(b,c)) -> (a,(b,c)) 
isoTriple' = 
     (l2r . r2l)                                   --. T.reversed (T.eta)
 === (\(a,(b,c)) -> (l2r . r2l) (a,(b,c)))         --. T.def '(.)
 === (\(a,(b,c)) -> (\x -> l2r (r2l x)) (a,(b,c))) --. T.beta
 === (\(a,(b,c)) -> l2r (r2l (a,(b,c))))           --. T.def 'r2l
 === (\(a,(b,c)) -> l2r ((a,b),c))                 --. T.def 'l2r
 === (\(a,(b,c)) -> (a,(b,c)))                     --. T.reversed (T.def 'id)
 === (\(a,(b,c)) -> id (a,(b,c)))                  --. T.eta
 === id                                            --. T.qed

-- {- AAAAA

{-
-- (3) Associativity
r2l <$> (as *&* (bs *&* cs)) = (as *&* bs) *&* cs 
тип обеих частей f a -> f b -> f c ---> f ((a, b), c)
-}
ml3 :: Monoidal f => f a -> f b -> f c -> f ((a, b), c)
ml3 as bs cs =
     fmap r2l (as *&* (bs *&* cs)) --. T.postulate
 === (as *&* bs) *&* cs            --. T.qed

ml3' :: Monoidal f => f a -> f b -> f c -> f (a, (b, c))
ml3' as bs cs =
    (as *&* (bs *&* cs))                      --. T.reversed (T.def 'id) -- [f1]
 === id (as *&* (bs *&* cs))                  --. T.reversed (T.prop 'f1)
 === fmap id (as *&* (bs *&* cs))             --. T.reversed (T.prop 'isoTriple')
 === fmap (l2r . r2l) (as *&* (bs *&* cs))    --. T.reversed (T.prop 'f2) -- [f2]
 === (fmap l2r . fmap r2l) (as *&* (bs *&* cs)) --. T.def '(.)
 === fmap l2r (fmap r2l (as *&* (bs *&* cs))) --. T.prop 'ml3
 === fmap l2r ((as *&* bs) *&* cs)            --. T.qed

--------------------
(***) :: (a -> a') -> (b -> b') -> (a, b) -> (a', b')
(***) g h p = (g (fst p), h (snd p))
{-
-- (4) Naturality
(g *** h) <$> (as *&* bs) = (g <$> as) *&* (h <$> bs)  
тип обеих частей (a -> a') -> (b -> b') -> f a -> f b ---> f (a', b')
ИЛИ по-другому
-- (4) Naturality'
bimap g h <$> (as *&* bs) = (g <$> as) *&* (h <$> bs) 
ИЛИ по-другому
-- (4) Naturality''
fmap (\(x, y) -> (g x, h y)) (as *&* bs) = fmap g as *&* fmap h bs  
-}

ml4 :: Monoidal f => (a1 -> a2) -> (b1 -> b2) -> f a1 -> f b1 -> f (a2, b2)
ml4 g h as bs =
     fmap (g *** h) (as *&* bs) --. T.postulate
 === fmap g as *&* fmap h bs    --. T.qed

{-
-- (1) Left identity
fmap snd (unit *&* bs) === bs
-}
mono1LawMaybe :: Maybe a -> Maybe a
mono1LawMaybe Nothing =
     fmap snd (unit *&* Nothing)      --. T.inst 'unit
 === fmap snd (Just () *&* Nothing)   --. T.inst '(*&*)
 === fmap snd Nothing                 --. T.inst 'fmap
 === Nothing                          --. T.qed
mono1LawMaybe (Just x) =  
     fmap snd (unit *&* Just x)    --. T.inst 'unit
 === fmap snd (Just () *&* Just x) --. T.inst '(*&*)
 === fmap snd (Just ((),x))        --. T.inst 'fmap
 === Just (snd ((),x))             --. T.def 'snd
 === Just x                        --. T.qed

{-
-- (2) Right identity
fmap fst (as *&* unit) === as 
-}
mono2LawMaybe :: Maybe a -> Maybe a
mono2LawMaybe Nothing =  
     fmap fst (Nothing *&* unit) --. T.inst '(*&*)
 === fmap fst Nothing            --. T.inst 'fmap
 === Nothing                     --. T.qed
mono2LawMaybe (Just x) =  
     fmap fst (Just x *&* unit)    --. T.inst 'unit
 === fmap fst (Just x *&* Just ()) --. T.inst '(*&*)
 === fmap fst (Just (x,()))        --. T.inst 'fmap
 === Just (fst (x,()))             --. T.def 'fst
 === Just x                        --. T.qed

{-
-- (3) Associativity
fmap r2l (as *&* (bs *&* cs)) ==== (as *&* bs) *&* cs
-}
-- Один общий закон вместо двух частных цепочек: case-split по всем
-- трём аргументам, каждая ветка — своя подцепочка; непокрытых
-- случаев больше нет, и регистрируется именно общее утверждение.
-- Ветки разворачиваются изнутри наружу: каждый T.inst переписывает
-- сайт, чей скрутиней уже известный конструктор.
mono3LawMaybe :: Maybe a -> Maybe b -> Maybe c -> Maybe ((a, b), c)
mono3LawMaybe as bs cs =
     fmap r2l (as *&* (bs *&* cs))
 === case (as, bs, cs) of
       (Nothing, _, _) ->
            fmap r2l (Nothing *&* (bs *&* cs))        --. T.inst '(*&*)
        === fmap r2l Nothing                          --. T.inst 'fmap
        === Nothing                                   --. T.reversed (T.inst '(*&*))
        === Nothing *&* cs                            --. T.reversed (T.inst '(*&*))
        === (Nothing *&* bs) *&* cs
       (Just a, Nothing, _) ->
            fmap r2l (Just a *&* (Nothing *&* cs))    --. T.inst '(*&*)
        === fmap r2l (Just a *&* Nothing)             --. T.inst '(*&*)
        === fmap r2l Nothing                          --. T.inst 'fmap
        === Nothing                                   --. T.reversed (T.inst '(*&*))
        === Nothing *&* cs                            --. T.reversed (T.inst '(*&*))
        === (Just a *&* Nothing) *&* cs
       (Just a, Just b, Nothing) ->
            fmap r2l (as *&* (bs *&* Nothing))        --. T.inst '(*&*)
        === fmap r2l (as *&* Nothing)                 --. T.inst '(*&*)
        === fmap r2l Nothing                          --. T.inst 'fmap
        === Nothing                                   --. T.reversed (T.inst '(*&*))
        === Just (a,b) *&* Nothing                    --. T.reversed (T.inst '(*&*))
        === (as *&* bs) *&* Nothing
       (Just a, Just b, Just c) ->
            fmap r2l (Just a *&* (Just b *&* Just c)) --. T.inst '(*&*)
        === fmap r2l (Just a *&* Just (b,c))          --. T.inst '(*&*)
        === fmap r2l (Just (a,(b,c)))                 --. T.inst 'fmap
        ===  Just (r2l (a,(b,c)))                     --. T.def 'r2l
        ===  Just ((a,b),c)                           --. T.reversed (T.inst '(*&*))
        === Just (a,b) *&* Just c                     --. T.reversed (T.inst '(*&*))
        === (Just a *&* Just b) *&* Just c
 === (as *&* bs) *&* cs                               --. T.qed

-------------------------------------------------------------
-- Всякий аппликативный функтор моноидален.

unit' :: Applicative f => f ()
unit' = pure ()

pair' :: Applicative f => f a -> f b -> f (a,b)
--pair' = liftA2 (,)
pair' as bs = pure (,) <*> as <*> bs  
{-
Покажите, что из аппликативных законов следуют моноидальные.
Иначе говоря покажите, что реализованные вами unit' и pair'
подчиняются законам моноидальных функторов.
-}

{-
(1) Left identity
snd <$> (unit *&* as) = as
-}
monLaw1 :: Applicative f => f b -> f b
monLaw1 as =
     fmap snd (pair' unit' as)               --. T.def 'pair'
 === fmap snd (pure (,) <*> unit' <*> as)    --. T.def 'unit'
 === fmap snd (pure (,) <*> pure () <*> as)    --. T.prop 'a3
 === fmap snd (pure ((,) ()) <*> as)          --. T.prop 'a0
 === fmap snd (fmap ((,) ()) as)             --. T.reversed (T.def '(.)) -- [f2]
 === (fmap snd . fmap ((,) ())) as           --. T.prop 'f2
 === fmap (snd . (,) ()) as                  --. T.def '(.)
 === fmap (\x -> snd ((),x)) as              --. T.def 'snd
 === fmap (\x -> x) as                       --. T.reversed (T.def 'id)
 === fmap (\x -> id x) as                    --. T.eta
 === fmap id as                              --. T.prop 'f1 -- [f1]
 === id as                                   --. T.def 'id
 === as                                      --. T.qed

 {-
 (2) Right identity
fst <$> (as *&* unit) = as 
 -}
monLaw2 :: Applicative f => f b -> f b
monLaw2 as =
     fmap fst (pair' as unit')                               --. T.def 'pair'
 === fmap fst (pure (,) <*> as <*> unit')                    --. T.def 'unit'
 === fmap fst (pure (,) <*> as <*> pure ())                    --. T.prop 'a2
 === fmap fst (pure ($ ()) <*> (pure (,) <*> as))             --. T.prop 'a0
 === fmap fst (fmap ($ ()) (pure (,) <*> as))                 --. T.prop 'a0
 === fmap fst (fmap ($ ()) (fmap (,) as))                     --. T.reversed (T.def '(.)) -- [f2]
 === fmap fst ((fmap ($ ()) . fmap (,)) as)                   --. T.prop 'f2
 === fmap fst (fmap (($ ()) . (,)) as)                        --. T.reversed (T.def '(.)) -- [f2]
 === (fmap fst . fmap (($ ()) . (,))) as                      --. T.prop 'f2
 === fmap (fst . (($ ()) . (,))) as                           --. T.prop 'lemmaML2
 === fmap id as                                               --. T.prop 'f1 -- [f1]
 === id as                                                    --. T.def 'id
 === as                                                       --. T.qed

lemmaML2 :: c -> c
lemmaML2 =
     (fst . (($ ()) . (,)))                 --. T.def '(.)
 === (\x -> fst ((($ ()) . (,)) x))         --. T.def '(.)
 === (\x -> fst ((\y -> ($ ()) ((,) y)) x)) --. T.beta
 === (\x -> fst (($ ()) ((,) x)))           --. T.def '($) -- SECTION
 === (\x -> fst (x,()))                     --. T.def 'fst
 === (\x -> x)                              --. T.reversed (T.def 'id)
 === (\x -> id x)                           --. T.eta
 === id                                     --. T.qed

{-
(3) Associativity
r2l <$> (as *&* (bs *&* cs)) = (as *&* bs) *&* cs 
для справки
r2l :: (a, (b, c)) -> ((a, b), c)
r2l (x, (y, z)) = ((x, y), z)
-}
monLaw3 :: Applicative f => f a -> f b -> f c -> f ((a, b), c)
monLaw3 as bs cs =
     fmap r2l (pair' as (pair' bs cs)) --. T.def 'pair'
 === fmap r2l (pure (,) <*> as <*> (pair' bs cs)) --. T.def 'pair'
 === fmap r2l (pure (,) <*> as <*> (pure (,) <*> bs <*> cs))   --. T.reversed (T.prop 'a4)
 === fmap r2l (pure (.) <*> (pure (,) <*> as) <*> (pure (,) <*> bs) <*> cs)   --. T.reversed (T.prop 'a4)
 === fmap r2l (pure (.) <*> pure (.) <*> pure (,) <*> as <*> (pure (,) <*> bs) <*> cs)    --. T.prop 'a3
 === fmap r2l (pure ((.) (.)) <*> pure (,) <*> as <*> (pure (,) <*> bs) <*> cs)    --. T.prop 'a3
 === fmap r2l (pure ((.) (.) (,)) <*> as <*> (pure (,) <*> bs) <*> cs)   --. T.reversed (T.prop 'a4)
 === fmap r2l (pure (.) <*> (pure ((.) (.) (,)) <*> as) <*> pure (,) <*> bs <*> cs)   --. T.reversed (T.prop 'a4)
 === fmap r2l (pure (.) <*> pure (.) <*> pure ((.) (.) (,)) <*> as <*> pure (,) <*> bs <*> cs)    --. T.prop 'a3
 === fmap r2l (pure ((.) (.)) <*> pure ((.) (.) (,)) <*> as <*> pure (,) <*> bs <*> cs)    --. T.prop 'a3
 === fmap r2l (pure (((.) (.)) ((.) (.) (,))) <*> as <*> pure (,) <*> bs <*> cs)   --. T.prop 'a2
 === fmap r2l (pure ($ (,)) <*> (pure (((.) (.)) ((.) (.) (,))) <*> as) <*> bs <*> cs)   --. T.reversed (T.prop 'a4)
 === fmap r2l (pure (.) <*> pure ($ (,)) <*> pure (((.) (.)) ((.) (.) (,))) <*> as <*> bs <*> cs)    --. T.prop 'a3
 === fmap r2l (pure ((.) ($ (,))) <*> pure (((.) (.)) ((.) (.) (,))) <*> as <*> bs <*> cs)    --. T.prop 'a3
 === fmap r2l (pure (((.) ($ (,))) (((.) (.)) ((.) (.) (,)))) <*> as <*> bs <*> cs)  --. T.prop 'lemmaML3'
 === fmap r2l (pure genR <*> as <*> bs <*> cs)   --. T.reversed (T.prop 'a0)
 === pure r2l <*> (pure genR <*> as <*> bs <*> cs)   --. T.reversed (T.prop 'a4)
 === pure (.) <*> pure r2l <*> (pure genR <*> as <*> bs) <*> cs    --. T.prop 'a3
 === pure ((.) r2l) <*> (pure genR <*> as <*> bs) <*> cs   --. T.reversed (T.prop 'a4)
 === pure (.) <*> pure ((.) r2l) <*> (pure genR <*> as) <*> bs <*> cs    --. T.prop 'a3
 === pure ((.) ((.) r2l)) <*> (pure genR <*> as) <*> bs <*> cs   --. T.reversed (T.prop 'a4)
 === pure (.) <*> pure ((.) ((.) r2l)) <*> pure genR <*> as <*> bs <*> cs    --. T.prop 'a3
 === pure ((.) ((.) ((.) r2l))) <*> pure genR <*> as <*> bs <*> cs    --. T.prop 'a3
 === pure ((.) ((.) ((.) r2l)) genR) <*> as <*> bs <*> cs  --. T.prop 'lemmaML3'''
 === pure (\x -> \y -> \z -> ((x,y),z)) <*> as <*> bs <*> cs --. T.reversed (T.prop 'lemmaML3'')
 === pure ((.) ((.) (,)) (,)) <*> as <*> bs <*> cs   --. T.reversed (T.prop 'a3)
 === pure ((.) ((.) (,))) <*> pure (,) <*> as <*> bs <*> cs   --. T.reversed (T.prop 'a3)
 === pure (.) <*> pure ((.) (,)) <*> pure (,) <*> as <*> bs <*> cs  --. T.prop 'a4
 === pure ((.) (,)) <*> (pure (,) <*> as) <*> bs <*> cs   --. T.reversed (T.prop 'a3)
 === pure (.) <*> pure (,) <*> (pure (,) <*> as) <*> bs <*> cs  --. T.prop 'a4
 === pure (,) <*> (pure (,) <*> as <*> bs) <*> cs --. T.reversed (T.def 'pair')
 === pure (,) <*> (pair' as bs) <*> cs --. T.reversed (T.def 'pair')
 === pair' (pair' as bs) cs 

genR :: a1 -> a2 -> a3 -> (a1, (a2, a3))
genR x y z = (x,(y,z))

lemmaML3' :: a1 -> a2 -> a3 -> (a1, (a2, a3))
lemmaML3' =
     (.) ($ (,)) (((.) (.)) ((.) (.) (,)))           --. T.def '(.)
 === (\x -> ($ (,)) (((.) (.)) ((.) (.) (,)) x))     --. T.def '($)
 === (\x -> ((.) (.) ((.) (.) (,)) x) (,))           --. T.def '(.)
 === (\x -> ((\x' -> (.) ((.) (.) (,) x')) x) (,))   --. T.beta
 === (\x -> (.) ((.) (.) (,) x) (,))                 --. T.def '(.)
 === (\x -> \y -> ((.) (.) (,) x) ((,) y))           --. T.def '(.)
 === (\x -> \y -> ((\x' -> (.) ((,) x')) x) ((,) y)) --. T.beta
 === (\x -> \y -> (.) ((,) x) ((,) y))               --. T.def '(.)
 === (\x -> \y -> \z -> (x, (y, z)))                 --. T.reversed (T.def 'genR) -- genR
 === (\x -> \y -> \z -> genR x y z)                  --. T.eta
 === (\x -> \y -> genR x y)                          --. T.eta
 === (\x -> genR x)                                  --. T.eta
 === genR

lemmaML3'' :: a1 -> a2 -> a3 -> ((a1, a2), a3)
lemmaML3'' = 
     (.) ((.) (,)) (,)            --. T.def '(.)
 === (\x -> (.) (,) ((,) x))      --. T.def '(.)
 === (\x -> \y -> (,) (x,y))
 === (\x -> \y -> \z -> ((x,y),z))

lemmaML3''' :: a -> b -> c -> ((a, b), c)
lemmaML3''' = 
     (.) ((.) ((.) r2l)) genR             --. T.def '(.)
 === (\x -> (.) ((.) r2l) (genR x))       --. T.def '(.)
 === (\x -> \y -> (.) r2l (genR x y))     --. T.def '(.)
 === (\x -> \y -> \z -> r2l (genR x y z)) --. T.def 'genR -- genR
 === (\x -> \y -> \z -> r2l (x,(y,z)))    --. T.def 'r2l
 === (\x -> \y -> \z -> ((x,y),z))



--------------------------------------------------------------- 
-- Всякий моноидальный функтор аппликативен.

apP :: (b -> c, b) -> c
--apP = uncurry ($)
apP (f, x) = f x

-- (<$) :: Functor f => a -> f b -> f a
pure' :: Monoidal f => a -> f a
-- pure' x = x <$ unit 
pure' x = fmap (const x) unit 
--pure' x = fmap (\_ -> x) unit 

ap' :: Monoidal f => f (a -> b) -> f a -> f b
ap' u v = fmap apP (u *&* v)
--ap' u v = fmap (\(g,x) -> g x) (u *&* v)
--ap' gs as = uncurry ($) <$> (gs *&* as)

{-
liftA' :: Monoidal f => (a -> b) -> f a -> f b
liftA' = fmap -- :)
-}

liftA2' :: Monoidal f => (a -> b -> c) -> f a -> f b -> f c
liftA2' f u v = fmap (\(x,y) -> f x y) (u *&* v) 
--liftA2' f u v = uncurry f <$> (u *&* v) 

liftA3' :: Monoidal f => (a -> b -> c -> d) -> f a -> f b -> f c -> f d
liftA3' f u v w = fmap (\((x,y),z) -> f x y z) (u *&* v *&* w) 
--liftA3' f u v w = uncurry (uncurry f) <$> ((u *&* v) *&* w) 

-----------------
-- Проверим аппликативную законность приведенных pure' и ap'
{-
uncurry ($) ((f *** g) p)  =  f (fst p) (g (snd p))
-}

-- apP ((g *** h) p) = g (fst p) (h (snd p))
lem0 :: (c -> b -> d) -> (a -> b) -> (c, a) -> d
lem0 g h p  = 
     apP ((g *** h) p)           --. T.def '(***)
 === apP (g (fst p), h (snd p))  --. T.def 'apP
 === g (fst p) (h (snd p))

{-
-- h = id в lem0
apP . (g *** id)  ==  uncurry g
-}
lem0' :: (a -> b -> c) -> (a, b) -> c
lem0' g  = 
     (apP . (g *** id))              --. T.def '(.)
 === (\p -> apP ((g *** id) p))      --. T.prop 'lem0
 === (\p -> g (fst p) (id (snd p)))  --. T.def 'id
 === (\p -> g (fst p) (snd p))       --. T.reversed (T.def 'uncurry)
 === (\p -> uncurry g p)             --. T.eta
 === uncurry g                       --. T.qed

{-
-- g = id в lem0
apP . (id *** h)  ==  uncurry (. h)
-}
lem0'' :: (a -> b) -> (b -> c, a) -> c
lem0'' g  = 
     (apP . (id *** g))                    --. T.def '(.)
 === (\p -> apP ((id *** g) p))            --. T.prop 'lem0
 === (\p -> id (fst p) (g (snd p)))        --. T.def 'id
 === (\p -> (fst p) (g (snd p)))           --. T.reversed (T.def '(.))
 === (\p -> (fst p . g) (snd p))           -- {section}
 === (\p -> (. g) (fst p) (snd p))         --. T.reversed (T.def 'uncurry)
 === (\p -> uncurry (. g) p)               --. T.eta
 === uncurry (. g)                         --. T.qed

{-
ap' (g <$> as) bs  ==  uncurry g <$> (as *&* bs)
-}
lem1 :: Monoidal f => (a -> b -> c) -> f a -> f b -> f c
lem1 g as bs  = 
     ap' (fmap g as) bs                     --. T.def 'ap'
 === fmap apP (fmap g as *&* bs)            --. T.reversed (T.def 'id)
 === fmap apP (fmap g as *&* id bs)         --. T.reversed (T.prop 'f1) -- [f1]
 === fmap apP (fmap g as *&* fmap id bs)    --. T.reversed (T.prop 'ml4)
 === fmap apP (fmap (g *** id) (as *&* bs)) --. T.reversed (T.def '(.)) -- [f2]
 === (fmap apP . fmap (g *** id)) (as *&* bs) --. T.prop 'f2
 === fmap (apP . (g *** id)) (as *&* bs)    --. T.prop 'lem0'
 === fmap (uncurry g) (as *&* bs)
{-
ap' hs (g <$> as) == uncurry (. g) <$> (hs *&* as)
-}
lem2 :: Monoidal f => (a -> b) -> f (b -> c) -> f a -> f c
lem2 g hs as  = 
     ap' hs (fmap g as)                     --. T.def 'ap'
 === fmap apP (hs *&* fmap g as)            --. T.reversed (T.def 'id)
 === fmap apP (id hs *&* fmap g as)         --. T.reversed (T.prop 'f1) -- [f1]
 === fmap apP (fmap id hs *&* fmap g as)    --. T.reversed (T.prop 'ml4)
 === fmap apP (fmap (id *** g) (hs *&* as)) --. T.reversed (T.def '(.)) -- [f2]
 === (fmap apP . fmap (id *** g)) (hs *&* as) --. T.prop 'f2
 === fmap (apP . (id *** g)) (hs *&* as)    --. T.prop 'lem0''
  === fmap (uncurry (. g)) (hs *&* as)

{-
(0')
pure g <*> as = g <$> as
-}

{-
Лемма 1
uncurry (const g) == g . snd
-}
lemmaAL0 :: (b -> c) -> (a,b) -> c
lemmaAL0 g  = 
     uncurry (const g)                --. T.reversed (T.eta)
 === (\p -> uncurry (const g) p)      --. T.def 'uncurry
 === (\p -> const g (fst p) (snd p))  --. T.def 'const
 === (\p -> g (snd p))                --. T.reversed (T.def '(.))
 === g . snd

appLaw0 :: Monoidal f => (a -> b) -> f a -> f b
appLaw0 g as = 
     ap' (pure' g) as                       --. T.def 'pure'
 === ap' (fmap (const g) unit) as           --. T.prop 'lem1
 === fmap (uncurry (const g)) (unit *&* as) --. T.prop 'lemmaAL0
 === fmap (g . snd) (unit *&* as)           --. T.reversed (T.prop 'f2) -- [f2]
 === (fmap g . fmap snd) (unit *&* as)      --. T.def '(.) 
 === fmap g (fmap snd (unit *&* as))        --. T.prop 'ml1
 === fmap g as

{-
(1') identity
pure id <*> as = as
-}
appLaw1' :: Monoidal f => f a -> f a
appLaw1' as = 
     ap' (pure' id) as  --. T.prop 'appLaw0
 === fmap id as         --. T.prop 'f1 --  [f1]
 === id as              --. T.def 'id
 === as

{-
(2') interchange
gs <*> pure a = pure ($ a) <*> gs
Альтернативная формулировки
gs <*> pure a = ($ a) <$> gs
-}

{-
(Лемма 2
uncurry ($) . (id *** const a) = ($ a) . fst
)
-}
lemmaAL2 :: p -> (p -> c, b) -> c
lemmaAL2 a = 
     uncurry (. const a)
 === uncurry (\f -> (. const a) f)             -- {section}
 === uncurry (\f -> f . const a)               --. T.def '(.)
 === uncurry (\f -> \x -> f (const a x))       --. T.def 'const
 === uncurry (\f -> \x -> f a)                 --. T.reversed (T.eta)
 === (\p -> uncurry (\f -> \x -> f a) p)       --. T.def 'uncurry
 === (\p -> (\f -> \x -> f a) (fst p) (snd p)) --. T.beta
 === (\p -> (\x -> fst p a) (snd p))           --. T.beta
 === (\p -> fst p a)                           --. T.reversed (T.def '($))
 === (\p -> ($) (fst p) a)                     -- {section}
 === (\p -> ($ a) (fst p))                     --. T.reversed (T.def '(.))
 === ($ a) . fst 

appLaw2 :: Monoidal f => f (a -> b) -> a -> f b
appLaw2 gs a = 
     ap' gs (pure' a)                         --. T.def 'pure'
 === ap' gs (fmap (const a) unit)             --. T.prop 'lem2 
 === fmap (uncurry (. const a)) (gs *&* unit) --. T.prop 'lemmaAL2
 === fmap (($ a) . fst) (gs *&* unit)         --. T.reversed (T.prop 'f2) -- [f2]
 === (fmap ($ a) . fmap fst) (gs *&* unit)    --. T.def '(.) 
 === fmap ($ a) (fmap fst (gs *&* unit))      --. T.prop 'ml2
 === fmap ($ a) gs                            --. T.reversed (T.prop 'appLaw0)
 === ap' (pure' ($ a)) gs


{-
(3') homomorphism
pure g <*> pure a = pure (g a)
-}
{-
Лемма 3
g . const a = const (g a)
-}
lemmaAL3 :: (a -> b) -> a -> x -> b
lemmaAL3 g a  = 
    (g . const a)          --. T.def '(.)
 === (\x -> g (const a x)) --. T.def 'const
 === (\x -> g a)           --. T.reversed (T.def 'const)
 === (\x -> const (g a) x) --. T.eta
 === const (g a)
 
appLaw3 :: Monoidal f => (a -> b) -> a -> f b
appLaw3 g a = 
     ap' (pure' g)  (pure' a)      --. T.prop 'appLaw0
 === fmap g (pure' a)             --. T.def 'pure'
 === fmap g (fmap (const a) unit) --. T.reversed (T.def '(.)) -- [f2]
 === (fmap g . fmap (const a)) unit --. T.prop 'f2
 === fmap (g . const a) unit      --. T.prop 'lemmaAL3
 === fmap (const (g a)) unit      --. T.reversed (T.def 'pure')
 === pure' (g a) 


{-
(4') composition
pure (.) <*> u <*> v <*> w = u <*> (v <*> w)
-}
{- L-LEMMA
uncurry (uncurry (.))  =  \((g,h),a) -> g (h a)
-}
lLemma :: ((b -> c, a -> b), a) -> c
lLemma =
    uncurry (uncurry (.))                                           --. T.reversed (T.eta) -- typed
 === (\((g,h),a) -> uncurry (uncurry (.)) ((g,h),a))                --. T.def 'uncurry
 === (\((g,h),a) -> uncurry (.) (fst ((g,h),a)) (snd ((g,h),a)))    --. T.def 'fst
 === (\((g,h),a) -> uncurry (.) (g,h) (snd ((g,h),a)))              --. T.def 'snd
 === (\((g,h),a) -> uncurry (.) (g,h) a)                            --. T.def 'uncurry
 === (\((g,h),a) -> (.) (fst (g,h)) (snd (g,h)) a)                  --. T.def 'fst
 === (\((g,h),a) -> (.) g (snd (g,h)) a)                            --. T.def 'snd
 === (\((g,h),a) -> (.) g h a)                                      --. T.def '(.)
 === \((g,h),a) -> g (h a)
{- R-LEMMA
uncurry (. uncurry ($)) . l2r  =  \((g,h),a) -> g (h a)
-}
rLemma :: ((b -> c, a -> b), a) -> c
rLemma =
     (uncurry (. apP) . l2r)                                   --. T.reversed (T.eta) -- typed
 === (\((g,h),a) -> (uncurry (. apP) . l2r) ((g,h),a))         --. T.def '(.)
 === (\((g,h),a) -> (\x -> uncurry (. apP) (l2r x)) ((g,h),a)) --. T.beta
 === (\((g,h),a) -> uncurry (. apP) (l2r ((g,h),a)))           --. T.def 'l2r
 === (\((g,h),a) -> uncurry (. apP) (g,(h,a)))                 --. T.def 'uncurry
 === (\((g,h),a) -> (. apP) (fst (g,(h,a))) (snd (g,(h,a))))   --. T.def 'fst
 === (\((g,h),a) -> (. apP) g (snd (g,(h,a))))                 --. T.def 'snd
 === (\((g,h),a) -> (. apP) g (h,a))                           -- {section}
 === (\((g,h),a) -> (g . apP) (h,a))                           --. T.def '(.)
 === (\((g,h),a) -> g (apP (h,a)))                             --. T.def 'apP
 === \((g,h),a) -> g (h a)
{- RL-LEMMA
uncurry (uncurry (.))  =  uncurry (. uncurry ($)) . l2r
-}
lrLemma :: ((b -> c, a -> b), a) -> c
lrLemma = 
     uncurry (uncurry (.))          --. T.prop 'lLemma
 === (\((g,h),a) -> g (h a))        --. T.reversed (T.prop 'rLemma)
 === uncurry (. apP) . l2r


appLaw4' :: Monoidal f => f (b -> c) -> f (a -> b) -> f a -> f c
appLaw4' gs hs as =
     ap' (ap' (ap' (pure' (.)) gs) hs) as                   --. T.prop 'appLaw0
 === ap' (ap' (fmap (.) gs) hs) as                          --. T.prop 'lem1
 === ap' (fmap (uncurry (.)) (gs *&* hs)) as                --. T.prop 'lem1
 === fmap (uncurry (uncurry (.))) ((gs *&* hs) *&* as)      --. T.prop 'lrLemma 
 === fmap (uncurry (. apP) . l2r) ((gs *&* hs) *&* as)      --. T.reversed (T.prop 'f2) -- [f2]
 === (fmap (uncurry (. apP)) . fmap l2r) ((gs *&* hs) *&* as) --. T.def '(.) 
 === fmap (uncurry (. apP)) (fmap l2r ((gs *&* hs) *&* as)) --. T.reversed (T.prop 'ml3')
 === fmap (uncurry (. apP)) (gs *&* (hs *&* as))            --. T.reversed (T.prop 'lem2)
 === ap' gs (fmap apP (hs *&* as))                          --. T.reversed (T.def 'ap')
 ===ap' gs (ap' hs as)
