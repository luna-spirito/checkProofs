{-# LANGUAGE TemplateHaskellQuotes #-}
module ProofsApplicative where

import ProofBase
import Tactic qualified as T
-- import Compose (composeAssoc, composeLeftNeutral)  -- Нужно только для пруфчекенга, живет в комментариях
-- import ProofsFunctor
import GHC.Base (undefined)

import Prelude hiding ((.), id, ($), const, flip, Functor(..), Applicative(..))

------------------------------------------

f1 :: Functor f => f a -> f a
f1  =
     fmap id  --. T.postulate
 === id       --. T.qed

f2 :: Functor f => (b -> c) -> (a -> b) ->  f a -> f c
f2 g h  =
     (fmap g . fmap h) --. T.postulate
 === (fmap (g . h))    --. T.qed



-- ApplicativeLaws
{-
(0)
pure g <*> as = fmap g as
-}
{-
(1) identity
pure id <*> as = as
-}
{-
(2) interchange
gs <*> pure a = pure ($ a) <*> gs
Альтернативная формулировки
gs <*> pure a = fmap ($ a) gs
-}
{-
(3) homomorphism
pure g <*> pure a = pure (g a)
-}
{-
(4) composition
pure (.) <*> hs <*> gs <*> as = hs <*> (gs <*> as)
-}
a0 :: Applicative f => (a -> b) -> f a -> f b
a0 g as  =
     pure g <*> as  --. T.postulate
 === fmap g as      --. T.qed

a1 :: Applicative f => f a -> f a
a1 as  =
     pure id <*> as  --. T.postulate
 === as              --. T.qed

a2 :: Applicative f => f (a -> b) -> a -> f b
a2 gs a  =
     gs <*> pure a     --. T.postulate
 === pure ($ a) <*> gs --. T.qed

a3 :: Applicative f => (a -> b) -> a -> f b
a3 g a  =
     pure g <*> pure a   --. T.postulate
 === pure (g a)          --. T.qed

a4 :: Applicative f => f (b -> c) -> f (a -> b) -> f a -> f c
a4 hs gs as  =
     pure (.) <*> hs <*> gs <*> as   --. T.postulate
 === hs <*> (gs <*> as)              --. T.qed


{- Это доказывается универсально из (0) закона
(1) identity
pure id <*> as = as
-}
app1Law :: Applicative f => f a -> f a
app1Law as =
     pure id <*> as   --. T.prop 'a0
 === fmap id as       --. T.prop 'f1
 === id as            --. T.def 'id
 === as               --. T.qed

---------------------------------------------------

{-
Покажите, что liftA удовлетворяет законам функтора
-}
liftA ::  Applicative f =>  (a -> b) -> f a -> f b
liftA g as = pure g <*> as

liftA_f1 :: Applicative f =>  f a -> f a
liftA_f1 as  =
     liftA id as     --. T.def 'liftA
 === pure id <*> as  --. T.prop 'a1
 === as              --. T.qed

liftA_f2 :: Applicative f => (b -> c) -> (a -> b) ->  f a -> f c
liftA_f2 g h as =
      (liftA g . liftA h) as                --. T.def '(.)
  === liftA g (liftA h as)                  --. T.def 'liftA
  === liftA g (pure h <*> as)               --. T.def 'liftA
  === pure g <*> (pure h <*> as)            --. T.reversed (T.prop 'a4)
  === pure (.) <*> pure g <*> pure h <*> as --. T.prop 'a3
  === pure ((.) g) <*> pure h <*> as        --. T.prop 'a3
  === pure (g . h) <*> as                   --. T.reversed (T.def 'liftA)
  === liftA (g . h) as                      --. T.qed


--------------------------------------------------
{-
Проверьте, что законы аппликативных функторов

-- (0)
fmap g xs  ===  pure g <*> xs
-- (1) Identity
pure id <*> v  ===  v
-- (2) Interchange
u <*> pure x  ===  pure ($ x) <*> u
-- (3) Homomorphism
pure g <*> pure x  ===  pure (g x)
-- (4) Composition
pure (.) <*> u <*> v <*> w  ===  u <*> (v <*> w)

выполняются для типа Maybe.

-----
Определения:

instance Functor Maybe where
  fmap _ Nothing  = Nothing     --. T.inst 'fmap
  fmap g (Just a) = Just (g a)  --. T.inst 'fmap

instance Applicative Maybe where
  pure = Just                   --. T.inst 'pure
  Nothing <*> _  = Nothing      --. T.inst '(<*>)
  Just g  <*> x  = fmap g x     --. T.inst '(<*>)

-}
class Functor f where
  fmap :: (a -> b) -> f a -> f b

instance Functor Maybe where
  fmap _ Nothing  = Nothing     -- L (Inst 'fmap)
  fmap g (Just a) = Just (g a)  -- L (Inst 'fmap)

class Functor f => Applicative f where
  pure :: a -> f a
  (<*>) :: f (a -> b) -> f a -> f b
  liftA2 :: (a -> b -> c) -> f a -> f b -> f c
  liftA2 f x = (<*>) (fmap f x)

instance Applicative Maybe where
  pure = Just                   -- L (Inst 'pure)
  Nothing <*> _  = Nothing      -- L (Inst '(<*>))
  Just g  <*> x  = fmap g x     -- L (Inst '(<*>))



-- fmap g v  =  pure g <*> v
ap0LawMaybe :: (a -> b) -> Maybe a -> Maybe b
ap0LawMaybe g v =
     pure g <*> v --. T.inst 'pure
 === Just g <*> v --. T.inst '(<*>)
 === fmap g v     --. T.qed

-- pure id <*> v  ===  v
ap1LawMaybe :: Maybe a -> Maybe a
ap1LawMaybe v =
     pure id <*> v --. T.inst 'pure
 === Just id <*> v --. T.inst '(<*>)
 === fmap id v     --. T.prop 'f1
 === id v          --. T.def 'id
 === v             --. T.qed

-- нам неоднократно потребуется лемма
lemma_JJ2J :: (a -> b) -> a -> Maybe b
lemma_JJ2J f x =
     Just f <*> Just x --. T.inst '(<*>)
 === fmap f (Just x)   --. T.inst 'fmap
 === Just (f x)        --. T.qed

-- pure g <*> pure x  ===  pure (g x)
ap2LawMaybe :: (a -> b) -> a -> Maybe b
ap2LawMaybe g x =
     pure g <*> pure x --. T.inst 'pure
 === Just g <*> pure x --. T.inst 'pure
 === Just g <*> Just x --. T.prop 'lemma_JJ2J
 === Just (g x)        --. T.reversed (T.inst 'pure)
 === pure (g x)        --. T.qed

-- u <*> pure x  ===  pure ($ x) <*> u
ap3LawMaybe :: Maybe (a -> b) -> a -> Maybe b
ap3LawMaybe Nothing x =
     pure ($ x) <*> Nothing --. T.inst 'pure
 === Just ($ x) <*> Nothing --. T.inst '(<*>)
 === fmap ($ x) Nothing     --. T.inst 'fmap
 === Nothing                --. T.reversed (T.inst '(<*>))
 === Nothing <*> pure x     --. T.qed
ap3LawMaybe (Just f) x =
     pure ($ x) <*> Just f --. T.inst 'pure
 === Just ($ x) <*> Just f --. T.prop 'lemma_JJ2J
 === Just (($ x) f)        --. T.def '($)
 === Just (f x)            --. T.reversed (T.prop 'lemma_JJ2J)
 === Just f <*> Just x     --. T.reversed (T.inst 'pure)
 === Just f <*> pure x     --. T.qed

-- pure (.) <*> u <*> v <*> w === u <*> (v <*> w)
ap4LawMaybe :: Maybe (b -> c) -> Maybe (a -> b) -> Maybe a -> Maybe c
ap4LawMaybe Nothing gs zs =
     pure (.) <*> Nothing <*> gs <*> zs --. T.inst 'pure
 === Just (.) <*> Nothing <*> gs <*> zs --. T.inst '(<*>)
 === fmap (.) Nothing <*> gs <*> zs     --. T.inst 'fmap
 === Nothing  <*> gs <*> zs             --. T.inst '(<*>)
 === Nothing <*> zs                     --. T.inst '(<*>)
 === Nothing                            --. T.reversed (T.inst '(<*>))
 === Nothing <*> (gs <*> zs)            --. T.qed
ap4LawMaybe (Just f) (Just g) (Just z) =
     pure (.) <*> Just f <*> Just g <*> Just z  --. T.inst 'pure
 === Just (.) <*> Just f <*> Just g <*> Just z  --. T.prop 'lemma_JJ2J
 === Just ((.) f)        <*> Just g <*> Just z  --. T.prop 'lemma_JJ2J
 === Just ((.) f g)                 <*> Just z  --. T.prop 'lemma_JJ2J
 === Just ((.) f g z)                           --. T.def '(.)
 === Just (f (g z))                             --. T.reversed (T.prop 'lemma_JJ2J)
 === Just f <*> Just (g z)                      --. T.reversed (T.prop 'lemma_JJ2J)
 === Just f <*> (Just g <*> Just z)             --. T.qed









--------------------------------------------------
-- Either
instance Functor (Either e) where
  fmap _ (Left e)  = (Left e)     -- L (Inst 'fmap)
  fmap g (Right a) = Right (g a)  -- L (Inst 'fmap)

instance Applicative (Either e) where
  pure = Right                   -- L (Inst 'pure)
  (Left e) <*> _  = (Left e)      -- L (Inst '(<*>))
  Right g  <*> x  = fmap g x     -- L (Inst '(<*>))



-- fmap g v  =  pure g <*> v
ap0LawEither :: (a -> b) -> Either e a -> Either e b
ap0LawEither g v =
     pure g <*> v --. T.inst 'pure
 === Right g <*> v --. T.inst '(<*>)
 === fmap g v     --. T.qed

-- pure id <*> v  ===  v
ap1LawEither :: Either e a -> Either e a
ap1LawEither v =
     pure id <*> v  --. T.inst 'pure
 === Right id <*> v --. T.inst '(<*>)
 === fmap id v      --. T.prop 'f1
 === id v           --. T.def 'id
 === v              --. T.qed

-- нам неоднократно потребуется лемма
lemma_JJ2J_eth :: (a -> b) -> a -> Either e b
lemma_JJ2J_eth f x =
     Right f <*> Right x --. T.inst '(<*>)
 === fmap f (Right x)    --. T.inst 'fmap
 === Right (f x)         --. T.qed

-- pure g <*> pure x  ===  pure (g x)
ap2LawEither :: (a -> b) -> a -> Either e b
ap2LawEither g x =
     pure g <*> pure x   --. T.inst 'pure
 === Right g <*> pure x  --. T.inst 'pure
 === Right g <*> Right x --. T.prop 'lemma_JJ2J_eth
 === Right (g x)         --. T.reversed (T.inst 'pure)
 === pure (g x)          --. T.qed

-- u <*> pure x  ===  pure ($ x) <*> u
ap3LawEither :: Either e (a -> b) -> a -> Either e b
ap3LawEither (Left e) x =
     pure ($ x) <*> (Left e)  --. T.inst 'pure
 === Right ($ x) <*> (Left e) --. T.inst '(<*>)
 === fmap ($ x) (Left e)      --. T.inst 'fmap
 === (Left e)                 --. T.reversed (T.inst '(<*>))
 === (Left e) <*> pure x      --. T.qed
ap3LawEither (Right f) x =
     pure ($ x) <*> Right f  --. T.inst 'pure
 === Right ($ x) <*> Right f --. T.prop 'lemma_JJ2J_eth
 === Right (($ x) f)         --. T.def '($)
 === Right (f x)             --. T.reversed (T.prop 'lemma_JJ2J_eth)
 === Right f <*> Right x     --. T.reversed (T.inst 'pure)
 === Right f <*> pure x      --. T.qed

-- pure (.) <*> u <*> v <*> w === u <*> (v <*> w)
ap4LawEither :: Either e (b -> c) -> Either e (a -> b) -> Either e a -> Either e c
ap4LawEither (Left e) gs zs =
     pure (.) <*> (Left e) <*> gs <*> zs  --. T.inst 'pure
 === Right (.) <*> (Left e) <*> gs <*> zs --. T.inst '(<*>)
 === fmap (.) (Left e) <*> gs <*> zs      --. T.inst 'fmap
 === (Left e)  <*> gs <*> zs              --. T.inst '(<*>)
 === (Left e) <*> zs                      --. T.inst '(<*>)
 === (Left e)                             --. T.reversed (T.inst '(<*>))
 === (Left e) <*> (gs <*> zs)             --. T.qed
ap4LawEither (Right f) (Right g) (Right z) =
     pure (.) <*> Right f <*> Right g <*> Right z   --. T.inst 'pure
 === Right (.) <*> Right f <*> Right g <*> Right z  --. T.prop 'lemma_JJ2J_eth
 === Right ((.) f)        <*> Right g <*> Right z   --. T.prop 'lemma_JJ2J_eth
 === Right ((.) f g)                 <*> Right z    --. T.prop 'lemma_JJ2J_eth
 === Right ((.) f g z)                              --. T.def '(.)
 === Right (f (g z))                                --. T.reversed (T.prop 'lemma_JJ2J_eth)
 === Right f <*> Right (g z)                        --. T.reversed (T.prop 'lemma_JJ2J_eth)
 === Right f <*> (Right g <*> Right z)              --. T.qed



---------------------------------------------------
-- Arrow
{-
instance Applicative ((->) e) where
  pure :: a -> e -> a
  pure z x = z

  (<*>) :: (e -> a -> b) -> (e -> a) -> e -> b
  (<*>) g h x = g x (h x)

  liftA2 :: (a -> b -> c) -> (e -> a) -> (e -> b) -> e -> c
  liftA2 g h1 h2 x = g (h1 x) (h2 x)
-}
instance Functor ((->) e) where
  fmap = (.)

instance Applicative ((->) e) where
  pure z x = z                   -- L (Inst 'pure)
  (<*>) g h x = g x (h x)      -- L (Inst '(<*>))
  liftA2 g h1 h2 x = g (h1 x) (h2 x)     -- L (Inst '(<*>))

{-
(0)
pure g <*> h === fmap g h
-}
app0LawArrow :: (a -> b) -> (e -> a) -> e -> b
app0LawArrow g h =
     pure g <*> h           --. T.inst '(<*>)
 === (\x -> pure g x (h x)) --. T.inst 'pure
 === (\x -> g (h x))        --. T.reversed (T.def '(.))
 === (g . h)                --. T.reversed (T.inst 'fmap)
 === fmap g h               --. T.qed

{-
(2) interchange
g <*> pure a === pure ($ a) <*> g
-}
app2LawArrow :: (e -> a -> b) -> a -> e -> b
app2LawArrow g a =
     g <*> pure a               --. T.inst '(<*>)
 === (\x -> g x (pure a x))     --. T.inst 'pure
 === (\x -> g x a)              --. T.reversed (T.def '($))
 === (\x -> ($) (g x) a)        --. T.postulate -- {section}
 === (\x -> ($ a) (g x))        --. T.reversed (T.inst 'pure)
 === (\x -> pure ($ a) x (g x)) --. T.reversed (T.inst '(<*>))
 === pure ($ a) <*> g           --. T.qed


{-
(3) homomorphism
pure g <*> pure a === pure (g a)
-}
app3LawArrow :: (a -> b) -> a -> e -> b
app3LawArrow g a =
     pure g <*> pure a           --. T.inst '(<*>)
 === (\x -> pure g x (pure a x)) --. T.inst 'pure
 === (\x -> g (pure a x))        --. T.inst 'pure
 === (\x -> g a)                 --. T.reversed (T.inst 'pure)
 === pure (g a)                  --. T.qed

 {-
(4) composition
pure (.) <*> h <*> g <*> u === h <*> (g <*> u)
-}
app4LawArrow :: (e -> b -> c) -> (e -> a -> b) -> (e -> a) -> e -> c
app4LawArrow h g u =
     pure (.) <*> h <*> g <*> u              --. T.inst '(<*>)
 === (\x -> pure (.) x (h x)) <*> g <*> u    --. T.inst 'pure
 === (\x -> (.) (h x)) <*> g <*> u           --. T.inst '(<*>)
 === (\y -> (\x -> (.) (h x)) y (g y)) <*> u --. T.beta
 === (\y -> (.) (h y) (g y)) <*> u           --. T.inst '(<*>)
 === (\z -> (\y -> (.) (h y) (g y)) z (u z)) --. T.beta
 === (\z -> (.) (h z) (g z) (u z))           --. T.def '(.)
 === (\z -> h z (g z (u z)))                 --. T.reversed (T.inst '(<*>))
 === (\z -> h z ((g <*> u) z))               --. T.reversed (T.inst '(<*>))
 === h <*> (g <*> u)                         --. T.qed



-- {- CMPS
---------------------------------------------------
-- Cmps (Определен в ProofsFunctor)
-- {-
newtype Cmps f g x = Cmps (f (g x))

instance (Functor f, Functor g) => Functor (Cmps f g) where
  fmap :: (Functor f, Functor g) => (a -> b) -> Cmps f g a -> Cmps f g b
  fmap f (Cmps xss) = Cmps (fmap (fmap f) xss)

-- -}
instance (Applicative f, Applicative g) => Applicative (Cmps f g) where
  pure :: a -> Cmps f g a
  pure x = Cmps (pure (pure x))
  (<*>) :: Cmps f g (a -> b) -> Cmps f g a -> Cmps f g b
  Cmps fss <*> Cmps xss = Cmps (fmap (<*>) fss <*> xss)




{-
(0)
pure g <*> h = fmap g h
-}
app0LawCmps :: (Applicative f, Applicative g) =>  (a -> b) -> Cmps f g a -> Cmps f g b
app0LawCmps g (Cmps ass) =
     pure g <*> Cmps ass                           --. T.inst 'pure
 === Cmps (pure (pure g)) <*> Cmps ass             --. T.inst '(<*>)
 === Cmps (fmap (<*>) (pure (pure g)) <*> ass)     --. T.reversed (T.prop 'a0)
 === Cmps (pure (<*>) <*> (pure (pure g)) <*> ass) --. T.prop 'a3
 === Cmps (pure ((<*>) (pure g)) <*> ass)          --. T.reversed (T.eta)
 === Cmps (pure (\z -> pure g <*> z) <*> ass)      --. T.prop 'a0
 === Cmps (pure (\z -> fmap g z) <*> ass)          --. T.eta
 === Cmps (pure (fmap g) <*> ass)                  --. T.prop 'a0
 === Cmps (fmap (fmap g) ass)                      --. T.reversed (T.inst 'fmap)
 === fmap g (Cmps ass)                             --. T.qed

{-
(2) interchange
g <*> pure a = pure ($ a) <*> g
-}
--      gs <*> pure a --. T.postulate
--  === pure ($ a) <*> gs
app2LawCmps :: (Applicative f, Applicative g) => Cmps f g (a -> b) -> a -> Cmps f g b
app2LawCmps (Cmps gss) a =
     Cmps gss <*> pure a                                          --. T.inst 'pure
 === Cmps gss <*> Cmps (pure (pure a))                            --. T.inst '(<*>)
 === Cmps (fmap (<*>) gss <*> pure (pure a))                      --. T.reversed (T.prop 'a0)
 === Cmps (pure (<*>) <*> gss <*> pure (pure a))                  --. T.prop 'a2
 === Cmps (pure ($ (pure a)) <*> (pure (<*>) <*> gss))            --. T.reversed (T.prop 'a4)
 === Cmps (pure (.) <*> pure ($ (pure a)) <*> pure (<*>) <*> gss) --. T.prop 'a3
 === Cmps (pure ((.) ($ (pure a))) <*> pure (<*>) <*> gss)        --. T.prop 'a3
 === Cmps (pure (((.) ($ (pure a))) (<*>)) <*> gss)               --. T.def '(.)
 === Cmps (pure (\z -> ($ (pure a)) ((<*>) z)) <*> gss)           --. T.postulate -- SECTION
 === Cmps (pure (\z -> (((<*>) z) $ (pure a))) <*> gss)           --. T.def '($)
 === Cmps (pure (\z -> z <*> pure a) <*> gss)                     --. T.prop 'a2
 === Cmps (pure (\z -> pure ($ a) <*> z) <*> gss)                 --. T.eta
 === Cmps (pure ((<*>) (pure ($ a))) <*> gss)                     --. T.reversed (T.prop 'a3)
 === Cmps (pure (<*>) <*> pure (pure ($ a)) <*> gss)              --. T.prop 'a0
 === Cmps (fmap (<*>) (pure (pure ($ a))) <*> gss)                --. T.reversed (T.inst '(<*>))
 === Cmps (pure (pure ($ a))) <*> Cmps gss                        --. T.reversed (T.inst 'pure)
 === pure ($ a) <*> Cmps gss                                      --. T.qed


{-
(3) homomorphism
pure g <*> pure a = pure (g a)
-}
app3LawCmps :: (Applicative f, Applicative g) => (a -> b) -> a -> Cmps f g b
app3LawCmps g a =
     pure g <*> pure a                                     --. T.inst 'pure
 === Cmps (pure (pure g)) <*> pure a                       --. T.inst 'pure
 === Cmps (pure (pure g)) <*> Cmps (pure (pure a))         --. T.inst '(<*>)
 === Cmps (fmap (<*>) (pure (pure g)) <*> pure (pure a))   --. T.reversed (T.prop 'a0)
 === Cmps (pure (<*>) <*> pure (pure g) <*> pure (pure a)) --. T.prop 'a3
 === Cmps (pure ((<*>) (pure g)) <*> pure (pure a))        --. T.prop 'a3
 === Cmps (pure ((pure g) <*> (pure a)))                   --. T.prop 'a3
 === Cmps (pure (pure (g a)))                              --. T.reversed (T.inst 'pure)
 === pure (g a)                                            --. T.qed

 {-
(4) composition
pure (.) <*> h <*> g <*> u = h <*> (g <*> u)
-}
app4LawCmps :: (Applicative f, Applicative g) =>
    Cmps f g (b -> c) -> Cmps f g (a -> b) -> Cmps f g a -> Cmps f g c
app4LawCmps (Cmps h) (Cmps g) (Cmps u) =
     pure (.) <*> Cmps h <*> Cmps g <*> Cmps u                                                      --. T.inst 'pure
 === Cmps (pure (pure (.))) <*> Cmps h <*> Cmps g <*> Cmps u                                        --. T.inst '(<*>)
 === Cmps (fmap (<*>) (pure (pure (.))) <*> h) <*> Cmps g <*> Cmps u                                --. T.reversed (T.prop 'a0)
 === Cmps (pure (<*>) <*> pure (pure (.)) <*> h) <*> Cmps g <*> Cmps u                              --. T.inst '(<*>)
 === Cmps (fmap (<*>) (pure (<*>) <*> pure (pure (.)) <*> h) <*> g)  <*> Cmps u                     --. T.prop 'a3
 === Cmps (fmap (<*>) (pure ((<*>) (pure (.))) <*> h) <*> g)  <*> Cmps u                            --. T.inst '(<*>)
 === Cmps (fmap (<*>) (fmap (<*>) (pure ((<*>) (pure (.))) <*> h) <*> g) <*> u)                     --. T.reversed (T.prop 'a0)
 === Cmps (fmap (<*>) (pure (<*>) <*> (pure ((<*>) (pure (.))) <*> h) <*> g) <*> u)                 --. T.reversed (T.prop 'a0)
 === Cmps (pure (<*>) <*> (pure (<*>) <*> (pure ((<*>) (pure (.))) <*> h) <*> g) <*> u)             --. T.reversed (T.prop 'a4)
 === Cmps (pure (<*>) <*> (pure (.) <*> pure (<*>) <*> pure ((<*>) (pure (.))) <*> h <*> g) <*> u)  --. T.prop 'a3
 === Cmps (pure (<*>) <*> (pure ((.) (<*>)) <*> pure ((<*>) (pure (.))) <*> h <*> g) <*> u)         --. T.prop 'a3
 === Cmps (pure (<*>) <*> (pure ((.) (<*>) ((<*>) (pure (.)))) <*> h <*> g) <*> u)                  --. T.reversed (T.prop 'a4)
 === Cmps (pure (.) <*> pure (<*>) <*> (pure ((.) (<*>) ((<*>) (pure (.)))) <*> h) <*> g <*> u)     --. T.prop 'a3
 === Cmps (pure ((.) (<*>)) <*> (pure ((.) (<*>) ((<*>) (pure (.)))) <*> h) <*> g <*> u)            --. T.reversed (T.prop 'a4)
 === Cmps (pure (.) <*> pure ((.) (<*>)) <*> pure ((.) (<*>) ((<*>) (pure (.)))) <*> h <*> g <*> u) --. T.prop 'a3
 === Cmps (pure ((.) ((.) (<*>))) <*> pure ((.) (<*>) ((<*>) (pure (.)))) <*> h <*> g <*> u)        --. T.prop 'a3
 === Cmps (pure ((.) ((.) (<*>)) ((.) (<*>) ((<*>) (pure (.))))) <*> h <*> g <*> u)                 --. T.extProp 'lemma0
 === Cmps (pure ((.) ($ (<*>)) ((.) (.) ((.) (.) (<*>)))) <*> h <*> g <*> u)                        --. T.reversed (T.prop 'a3)
 === Cmps (pure ((.) ($ (<*>))) <*> pure ((.) (.) ((.) (.) (<*>))) <*> h <*> g <*> u)               --. T.reversed (T.prop 'a3)
 === Cmps (pure (.) <*> pure ($ (<*>)) <*> pure ((.) (.) ((.) (.) (<*>))) <*> h <*> g <*> u)        --. T.prop 'a4
 === Cmps (pure ($ (<*>)) <*> (pure ((.) (.) ((.) (.) (<*>))) <*> h) <*> g <*> u)                   --. T.reversed (T.prop 'a2)
 === Cmps (pure ((.) (.) ((.) (.) (<*>))) <*> h <*> pure (<*>) <*> g <*> u)                         --. T.reversed (T.prop 'a3)
 === Cmps (pure ((.) (.)) <*> pure ((.) (.) (<*>)) <*> h <*> pure (<*>) <*> g <*> u)                --. T.reversed (T.prop 'a3)
 === Cmps (pure (.) <*> pure (.) <*> pure ((.) (.) (<*>)) <*> h <*> pure (<*>) <*> g <*> u)         --. T.prop 'a4
 === Cmps (pure (.) <*> (pure ((.) (.) (<*>)) <*> h) <*> pure (<*>) <*> g <*> u)                    --. T.prop 'a4
 === Cmps (pure ((.) (.) (<*>)) <*> h <*> (pure (<*>) <*> g) <*> u)                                 --. T.prop 'a0
 === Cmps (pure ((.) (.) (<*>)) <*> h <*> fmap (<*>) g <*> u)                                       --. T.reversed (T.prop 'a3)
 === Cmps (pure ((.) (.)) <*> pure (<*>) <*> h <*> fmap (<*>) g <*> u)                              --. T.reversed (T.prop 'a3)
 === Cmps (pure (.) <*> pure (.) <*> pure (<*>) <*> h <*> fmap (<*>) g <*> u)                       --. T.prop 'a4
 === Cmps (pure (.) <*> (pure (<*>) <*> h) <*> fmap (<*>) g <*> u)                                  --. T.prop 'a0
 === Cmps (pure (.) <*> fmap (<*>) h <*> fmap (<*>) g <*> u)                                        --. T.prop 'a4
 === Cmps (fmap (<*>) h <*> (fmap (<*>) g <*> u))                                                   --. T.reversed (T.inst '(<*>))
 === Cmps h <*> Cmps (fmap (<*>) g <*> u)                                                           --. T.reversed (T.inst '(<*>))
 === Cmps h <*> (Cmps g <*> Cmps u)                                                                 --. T.qed

lemma0 :: Applicative f => f (b -> c) -> f (a -> b) -> f a -> f c
lemma0 hs gs as =
     ((.) ((.) (<*>)) ((.) (<*>) ((<*>) (pure (.))))) hs gs as --. T.def '(.)
 === ((.) (<*>) (((.) (<*>) ((<*>) (pure (.)))) hs)) gs as     --. T.def '(.)
 === ((.) (<*>) ((<*>) (pure (.)))) hs gs <*> as               --. T.def '(.)
 === pure (.) <*> hs <*> gs <*> as                             --. T.prop 'a4
 === hs <*> ( gs <*> as)                                       --. T.reversed (T.def '(.))
 === (.) ((<*>) hs) ((<*>) gs) as                              --. T.reversed (T.def '(.))
 === (.) ((.) ((<*>) hs)) (<*>) gs as                          --. T.reversed (T.def '(.))
 === (.) ((.) (.) (<*>) hs) (<*>) gs as                        --. T.reversed (T.def '(.))
 === ((.) (.) ((.) (.) (<*>)) hs) (<*>) gs as                  --. T.reversed (T.def '($))
 === (($ (<*>)) ((.) (.) ((.) (.) (<*>)) hs)) gs as            --. T.reversed (T.def '(.))
 === ((.) ($ (<*>)) ((.) (.) ((.) (.) (<*>)))) hs gs as        --. T.qed
-- CMPS -}
