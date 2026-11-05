 {-# LANGUAGE InstanceSigs #-}
{-# LANGUAGE TemplateHaskellQuotes #-}
module ExampleNotImpl where

import ProofBase
import Tactic qualified as T
-- import Compose (composeAssoc, composeLeftNeutral)  -- Нужно только для пруфчекенга, живет в комментариях
-- import ProofsFunctor
-- import ProofsApplicative

import Control.Applicative (ZipList)
-- import Control.Monad.State.Lazy
-- import Data.Functor --(($>),(<$))
import Prelude hiding ((.), id, ($), const, flip, Functor(..), Applicative(..), Monad(..))

-- {- CMPS
---------------------------------------------------
-- Cmps (Определен в ProofsFunctor)
-- {-
class Functor f where 
  fmap :: (a -> b) -> f a -> f b

class Functor f => Applicative f where
  pure :: a -> f a
  (<*>) :: f (a -> b) -> f a -> f b
  liftA2 :: (a -> b -> c) -> f a -> f b -> f c
  liftA2 f x = (<*>) (fmap f x)

infixl 1 >>=

class Applicative m => Monad m where
    (>>=) :: m a -> (a -> m b) -> m b 
    return :: a -> m a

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

instance Functor ((->) e) where
  fmap  = (.)     -- L (Inst 'fmap)

-- Заглушки вместо лемм из ProofsApplicative: имена нужны в scope для
-- Name-цитат, но без аннотаций они не становятся постулатами
a0 :: Applicative f => (a -> a) -> f a -> f a
a0 g as = pure g <*> as

a2 :: Applicative f => f (a -> b) -> a -> f b
a2 gs a = gs <*> pure a

a3 :: Applicative f => (a -> b) -> a -> f b
a3 g a = pure g <*> pure a

a4 :: Applicative f => f (b -> c) -> f (a -> b) -> f a -> f c
a4 hs gs as = pure (.) <*> hs <*> gs <*> as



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
 === Cmps (pure ((<*>) (pure ($ a))) <*> gss)                     --. T.prop 'a3
 === Cmps (pure (<*>) <*> pure (pure ($ a)) <*> gss)              --. T.prop 'a0
 === Cmps (fmap (<*>) (pure (pure ($ a))) <*> gss)                --. T.inst '(<*>)
 === Cmps (pure (pure ($ a))) <*> Cmps gss                        --. T.inst 'pure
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
 === Cmps (fmap (<*>) (pure (pure g)) <*> pure (pure a))   --. T.prop 'a0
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
 === Cmps (fmap (<*>) (pure (pure (.))) <*> h) <*> Cmps g <*> Cmps u                                --. T.prop 'a0
 === Cmps (pure (<*>) <*> pure (pure (.)) <*> h) <*> Cmps g <*> Cmps u                              --. T.inst '(<*>)
 === Cmps (fmap (<*>) (pure ((<*>) (pure (.))) <*> h) <*> g)  <*> Cmps u                            --. T.inst '(<*>)
 === Cmps (fmap (<*>) (fmap (<*>) (pure ((<*>) (pure (.))) <*> h) <*> g) <*> u)                     --. T.prop 'a0
 === Cmps (fmap (<*>) (pure (<*>) <*> (pure ((<*>) (pure (.))) <*> h) <*> g) <*> u)                 --. T.prop 'a0
 === Cmps (pure (<*>) <*> (pure (<*>) <*> (pure ((<*>) (pure (.))) <*> h) <*> g) <*> u)             --. T.prop 'a0
 === Cmps (pure (<*>) <*> (pure (<*>) <*> (pure ((<*>) (pure (.))) <*> h) <*> g) <*> u)             --. T.prop 'a4
 === Cmps (pure (<*>) <*> (pure (.) <*> pure (<*>) <*> pure ((<*>) (pure (.))) <*> h <*> g) <*> u)  --. T.prop 'a3
 === Cmps (pure (<*>) <*> (pure ((.) (<*>)) <*> pure ((<*>) (pure (.))) <*> h <*> g) <*> u)         --. T.prop 'a3
 === Cmps (pure (<*>) <*> (pure ((.) (<*>) ((<*>) (pure (.)))) <*> h <*> g) <*> u)                  --. T.prop 'a4
 === Cmps (pure (.) <*> pure (<*>) <*> (pure ((.) (<*>) ((<*>) (pure (.)))) <*> h) <*> g <*> u)     --. T.prop 'a3
 === Cmps (pure ((.) (<*>)) <*> (pure ((.) (<*>) ((<*>) (pure (.)))) <*> h) <*> g <*> u)            --. T.prop 'a4
 === Cmps (pure (.) <*> pure ((.) (<*>)) <*> pure ((.) (<*>) ((<*>) (pure (.)))) <*> h <*> g <*> u) --. T.prop 'a3
 === Cmps (pure ((.) ((.) (<*>))) <*> pure ((.) (<*>) ((<*>) (pure (.)))) <*> h <*> g <*> u)        --. T.prop 'a3
 === Cmps (pure ((.) ((.) (<*>)) ((.) (<*>) ((<*>) (pure (.))))) <*> h <*> g <*> u)                 --. T.prop 'lemma0
 === Cmps (pure ((.) ($ (<*>)) ((.) (.) ((.) (.) (<*>)))) <*> h <*> g <*> u)                        --. T.prop 'a3
 === Cmps (pure ((.) ($ (<*>))) <*> pure ((.) (.) ((.) (.) (<*>))) <*> h <*> g <*> u)               --. T.prop 'a3
 === Cmps (pure (.) <*> pure ($ (<*>)) <*> pure ((.) (.) ((.) (.) (<*>))) <*> h <*> g <*> u)        --. T.prop 'a4
 === Cmps (pure ($ (<*>)) <*> (pure ((.) (.) ((.) (.) (<*>))) <*> h) <*> g <*> u)                   --. T.prop 'a2
 === Cmps (pure ((.) (.) ((.) (.) (<*>))) <*> h <*> pure (<*>) <*> g <*> u)                         --. T.prop 'a3
 === Cmps (pure ((.) (.)) <*> pure ((.) (.) (<*>)) <*> h <*> pure (<*>) <*> g <*> u)                --. T.prop 'a0
 === Cmps (pure (.) <*> pure (.) <*> pure ((.) (.) (<*>)) <*> h <*> pure (<*>) <*> g <*> u)         --. T.prop 'a3
 === Cmps (pure (.) <*> (pure ((.) (.) (<*>)) <*> h) <*> pure (<*>) <*> g <*> u)                    --. T.prop 'a3
 === Cmps (pure ((.) (.) (<*>)) <*> h <*> (pure (<*>) <*> g) <*> u)                                 --. T.prop 'a0
 === Cmps (pure ((.) (.) (<*>)) <*> h <*> fmap (<*>) g <*> u)                                       --. T.prop 'a3
 === Cmps (pure ((.) (.)) <*> pure (<*>) <*> h <*> fmap (<*>) g <*> u)                              --. T.prop 'a0
 === Cmps (pure (.) <*> pure (.) <*> pure (<*>) <*> h <*> fmap (<*>) g <*> u)                       --. T.prop 'a3
 === Cmps (pure (.) <*> (pure (<*>) <*> h) <*> fmap (<*>) g <*> u)                                  --. T.prop 'a0
 === Cmps (pure (.) <*> fmap (<*>) h <*> fmap (<*>) g <*> u)                                        --. T.prop 'a0
 === Cmps (pure (.) <*> fmap (<*>) h <*> fmap (<*>) g <*> u)                                        --. T.prop 'a4
 === Cmps (fmap (<*>) h <*> (fmap (<*>) g <*> u))                                                   --. T.inst '(<*>)
 === Cmps h <*> Cmps (fmap (<*>) g <*> u)                                                           --. T.inst '(<*>)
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







-- {- STATE
-- State

newtype State s a = State (s -> (s, a)) --{ runState :: s -> (s, a) }
runState :: State s a -> s -> (s, a)
runState (State f) a = f a

instance Functor (State s) where
  fmap :: (a -> b) -> State s a -> State s b
  fmap f (State g) = State (\s -> case g s of (s', a) -> (s', f a)) -- let (s', a) = g s in (s', f a))

--functor1LawState ::  (e -> a) -> (e -> a)
functor1LawState :: State s b -> State s b
functor1LawState (State g) =
     fmap id (State g)                               --. T.inst 'fmap
 === State (\s -> case g s of (s', a) -> (s', id a)) --. T.def 'id
 === State (\s -> case g s of (s', a) -> (s', a))    --. T.postulate -- UNCASE??
 === State (\s -> g s)                               --. T.eta
 === State g                                         --. T.qed

-- STATE -}


