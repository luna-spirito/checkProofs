{-# LANGUAGE TemplateHaskellQuotes #-}
module ProofsLaws where

import ProofBase
import Tactic qualified as T
import Prelude hiding ((.), id, ($), const, flip, Functor(..), Applicative(..), Monad(..))

infixl 4 <*>
infixl 1 >>=

-- A class from base comes with no laws. A wrapper class attaches them:
-- a law is stated as the default definition of one of its methods, and
-- every instance of the class has to prove it by defining that method
-- as a chain from the law's left-hand side to its right-hand side.
-- Where a dictionary of the class is in scope the law is a lemma:
-- @T.law 'functorId@.

class Functor f where
  fmap :: (a -> b) -> f a -> f b

class Functor f => FunctorL f where
  functorId :: f a -> f a
  functorId xs = fmap id xs === xs
  functorComp :: (b -> c) -> (a -> b) -> f a -> f c
  functorComp g h xs = fmap g (fmap h xs) === fmap (g . h) xs

composeAssoc :: (b -> c) -> (a1 -> b) -> (a -> a1) -> a -> c
composeAssoc f g h =
     (.) f ((.) g h)             --. T.def '(.)
 === (\x -> f ((.) g h x))       --. T.def '(.)
 === (\x -> f (g (h x)))         --. T.reversed (T.def '(.))
 === (\x -> ((.) f g) (h x))     --. T.reversed (T.def '(.))
 === (.) ((.) f g) h

-- Maybe
instance Functor Maybe where
  fmap _ Nothing  = Nothing
  fmap g (Just a) = Just (g a)

instance FunctorL Maybe where
  functorId Nothing  = fmap id Nothing --. T.inst 'fmap === Nothing
  functorId (Just a) =
       fmap id (Just a) --. T.inst 'fmap
    === Just (id a)     --. T.def 'id
    === Just a
  functorComp g h Nothing =
       fmap g (fmap h Nothing) --. T.inst 'fmap
    === fmap g Nothing         --. T.inst 'fmap
    === Nothing                --. T.reversed (T.inst 'fmap)
    === fmap (g . h) Nothing
  functorComp g h (Just a) =
       fmap g (fmap h (Just a)) --. T.inst 'fmap
    === fmap g (Just (h a))     --. T.inst 'fmap
    === Just (g (h a))          --. T.reversed (T.def '(.))
    === Just ((g . h) a)        --. T.reversed (T.inst 'fmap)
    === fmap (g . h) (Just a)

-- List: by induction
instance Functor [] where
  fmap _ []     = []
  fmap g (x:xs) = g x : fmap g xs

instance FunctorL [] where
  functorId xs =
       fmap id xs
    === case xs of
         [] ->
              fmap id []          --. T.inst 'fmap
           === []
         y:ys ->
              fmap id (y:ys)      --. T.inst 'fmap
           === id y : fmap id ys  --. T.def 'id
           === y : fmap id ys     --. T.rec
           === y : ys
    === xs
  functorComp g h xs =
       fmap g (fmap h xs)
    === case xs of
         [] ->
              fmap g (fmap h [])          --. T.inst 'fmap
           === fmap g []                 --. T.inst 'fmap
           === []                        --. T.reversed (T.inst 'fmap)
           === fmap (g . h) []
         y:ys ->
              fmap g (fmap h (y:ys))         --. T.inst 'fmap
           === fmap g (h y : fmap h ys)      --. T.inst 'fmap
           === g (h y) : fmap g (fmap h ys)  --. T.rec
           === g (h y) : fmap (g . h) ys     --. T.reversed (T.def '(.))
           === (g . h) y : fmap (g . h) ys   --. T.reversed (T.inst 'fmap)
           === fmap (g . h) (y:ys)
    === fmap (g . h) xs

-- Arrow
instance Functor ((->) e) where
  fmap = (.)

instance FunctorL ((->) e) where
  functorId f =
       fmap id f          --. T.inst 'fmap
    === (id . f)          --. T.def '(.)
    === (\x -> id (f x))  --. T.def 'id
    === (\x -> f x)       --. T.eta
    === f
  functorComp g h f =
       (fmap g (fmap h f))  --. T.inst 'fmap
    === (fmap g (h . f))    --. T.inst 'fmap
    === (g . (h . f))       --. T.prop 'composeAssoc
    === ((g . h) . f)       --. T.reversed (T.inst 'fmap)
    === fmap (g . h) f

-- Composition of functors: proved from the laws of the components,
-- which are the constraints of the instance
newtype Cmps f g x = Cmps (f (g x))

instance (Functor f, Functor g) => Functor (Cmps f g) where
  fmap f (Cmps xss) = Cmps (fmap (fmap f) xss)

instance (FunctorL f, FunctorL g) => FunctorL (Cmps f g) where
  functorId (Cmps xss) =
       fmap id (Cmps xss)             --. T.inst 'fmap
    === Cmps (fmap (fmap id) xss)     --. T.extLaw 'functorId
    === Cmps (fmap (\x -> x) xss)     --. T.reversed (T.def 'id)
    === Cmps (fmap id xss)            --. T.law 'functorId
    === Cmps xss
  functorComp g h (Cmps xss) =
       fmap g (fmap h (Cmps xss))                   --. T.inst 'fmap
    === fmap g (Cmps (fmap (fmap h) xss))           --. T.inst 'fmap
    === Cmps (fmap (fmap g) (fmap (fmap h) xss))    --. T.law 'functorComp
    === Cmps (fmap ((fmap g) . (fmap h)) xss)       --. T.def '(.)
    === Cmps (fmap (\x -> fmap g (fmap h x)) xss)   --. T.law 'functorComp
    === Cmps (fmap (\x -> fmap (g . h) x) xss)      --. T.eta
    === Cmps (fmap (fmap (g . h)) xss)              --. T.reversed (T.inst 'fmap)
    === fmap (g . h) (Cmps xss)

-- In a constraint's scope the law is a lemma
fmapIdTwice :: FunctorL f => f a -> f a
fmapIdTwice xs =
     fmap id (fmap id xs) --. T.law 'functorId
 === fmap id xs           --. T.law 'functorId
 === xs

class Functor f => Applicative f where
  pure  :: a -> f a
  (<*>) :: f (a -> b) -> f a -> f b

class Applicative f => ApplicativeL f where
  applicativeId :: f a -> f a
  applicativeId xs = pure id <*> xs === xs
  applicativeHomomorphism :: (a -> b) -> a -> f b
  applicativeHomomorphism g x = pure g <*> pure x === pure (g x)
  applicativeInterchange :: f (a -> b) -> a -> f b
  applicativeInterchange gs x = gs <*> pure x === pure ($ x) <*> gs
  applicativeComp :: f (b -> c) -> f (a -> b) -> f a -> f c
  applicativeComp hs gs xs = pure (.) <*> hs <*> gs <*> xs === hs <*> (gs <*> xs)

instance Applicative Maybe where
  pure = Just
  Nothing <*> _  = Nothing
  Just g  <*> x  = fmap g x

justApp :: (a -> b) -> a -> Maybe b
justApp f x =
     Just f <*> Just x --. T.inst '(<*>)
 === fmap f (Just x)   --. T.inst 'fmap
 === Just (f x)

instance ApplicativeL Maybe where
  applicativeId xs =
       pure id <*> xs --. T.inst 'pure
    === Just id <*> xs --. T.inst '(<*>)
    === fmap id xs     --. T.law 'functorId
    === xs
  applicativeHomomorphism g x =
       pure g <*> pure x --. T.inst 'pure
    === Just g <*> pure x --. T.inst 'pure
    === Just g <*> Just x --. T.prop 'justApp
    === Just (g x)        --. T.reversed (T.inst 'pure)
    === pure (g x)
  applicativeInterchange Nothing x =
       Nothing <*> pure x         --. T.inst '(<*>)
    === Nothing                  --. T.reversed (T.inst 'fmap)
    === fmap ($ x) Nothing       --. T.reversed (T.inst '(<*>))
    === Just ($ x) <*> Nothing   --. T.reversed (T.inst 'pure)
    === pure ($ x) <*> Nothing
  applicativeInterchange (Just f) x =
       Just f <*> pure x            --. T.inst 'pure
    === Just f <*> Just x           --. T.prop 'justApp
    === Just (f x)                  --. T.reversed (T.def '($))
    === Just (($ x) f)              --. T.reversed (T.prop 'justApp)
    === Just ($ x) <*> Just f       --. T.reversed (T.inst 'pure)
    === pure ($ x) <*> Just f
  applicativeComp Nothing gs zs =
       pure (.) <*> Nothing <*> gs <*> zs  --. T.inst 'pure
    === Just (.) <*> Nothing <*> gs <*> zs --. T.inst '(<*>)
    === fmap (.) Nothing <*> gs <*> zs     --. T.inst 'fmap
    === Nothing <*> gs <*> zs              --. T.inst '(<*>)
    === Nothing <*> zs                     --. T.inst '(<*>)
    === Nothing                            --. T.reversed (T.inst '(<*>))
    === Nothing <*> (gs <*> zs)
  applicativeComp (Just f) Nothing zs =
       pure (.) <*> Just f <*> Nothing <*> zs  --. T.inst 'pure
    === Just (.) <*> Just f <*> Nothing <*> zs --. T.inst '(<*>)
    === fmap (.) (Just f) <*> Nothing <*> zs   --. T.inst 'fmap
    === Just ((.) f) <*> Nothing <*> zs        --. T.inst '(<*>)
    === fmap ((.) f) Nothing <*> zs            --. T.inst 'fmap
    === Nothing <*> zs                         --. T.inst '(<*>)
    === Nothing                                --. T.reversed (T.inst 'fmap)
    === fmap f Nothing                         --. T.reversed (T.inst '(<*>))
    === fmap f (Nothing <*> zs)                --. T.reversed (T.inst '(<*>))
    === Just f <*> (Nothing <*> zs)
  applicativeComp (Just f) (Just g) zs =
       pure (.) <*> Just f <*> Just g <*> zs  --. T.inst 'pure
    === Just (.) <*> Just f <*> Just g <*> zs --. T.inst '(<*>)
    === fmap (.) (Just f) <*> Just g <*> zs   --. T.inst 'fmap
    === Just ((.) f) <*> Just g <*> zs        --. T.inst '(<*>)
    === fmap ((.) f) (Just g) <*> zs          --. T.inst 'fmap
    === Just ((.) f g) <*> zs                 --. T.inst '(<*>)
    === fmap ((.) f g) zs                     --. T.def '(.)
    === fmap (\x -> f (g x)) zs              --. T.reversed (T.def '(.))
    === fmap ((f . g)) zs                     --. T.reversed (T.law 'functorComp)
    === fmap f (fmap g zs)                    --. T.reversed (T.inst '(<*>))
    === fmap f (Just g <*> zs)                --. T.reversed (T.inst '(<*>))
    === Just f <*> (Just g <*> zs)

class Applicative m => Monad m where
  (>>=) :: m a -> (a -> m b) -> m b
  return :: a -> m a

class Monad m => MonadL m where
  monadLeftId :: a -> (a -> m b) -> m b
  monadLeftId a k = return a >>= k === k a
  monadRightId :: m a -> m a
  monadRightId m = m >>= return === m
  monadAssoc :: m a -> (a -> m b) -> (b -> m c) -> m c
  monadAssoc m k k' = m >>= k >>= k' === m >>= \x -> k x >>= k'

instance Monad Maybe where
  return = Just
  Nothing >>= _ = Nothing
  Just x >>= k  = k x

instance MonadL Maybe where
  monadLeftId a k =
       return a >>= k --. T.inst 'return
    === Just a >>= k  --. T.inst '(>>=)
    === k a
  monadRightId Nothing =
       Nothing >>= return --. T.inst '(>>=)
    === Nothing
  monadRightId (Just x) =
       Just x >>= return --. T.inst '(>>=)
    === return x         --. T.inst 'return
    === Just x
  monadAssoc Nothing k k' =
       Nothing >>= k >>= k'          --. T.inst '(>>=)
    === Nothing >>= k'               --. T.inst '(>>=)
    === Nothing                      --. T.reversed (T.inst '(>>=))
    === Nothing >>= \x -> k x >>= k'
  monadAssoc (Just x) k k' =
       Just x >>= k >>= k'              --. T.inst '(>>=)
    === k x >>= k'                      --. T.reversed (T.inst '(>>=))
    === Just x >>= \y -> k y >>= k'

-- Every monad with laws is a functor with laws
liftML :: MonadL m => (a -> b) -> m a -> m b
liftML f m = m >>= return . f

liftMId :: MonadL m => m a -> m a
liftMId m =
     liftML id m               --. T.def 'liftML
 === (m >>= return . id)       --. T.def '(.)
 === (m >>= \x -> return (id x)) --. T.def 'id
 === (m >>= \x -> return x)    --. T.eta
 === m >>= return              --. T.law 'monadRightId
 === m
