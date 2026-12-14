{-# LANGUAGE TemplateHaskellQuotes #-}
module ProofsLawsFailure where

import ProofBase
import Tactic qualified as T
import Prelude hiding ((.), id, ($), const, flip, Functor(..))

-- A law stated as the default definition of a class method.
class Functor f where
  fmap :: (a -> b) -> f a -> f b

class Functor f => FunctorL f where
  functorId :: f a -> f a
  functorId xs = fmap id xs === xs

-- A law whose statement does not use the class dictionary is not a
-- property of the instances and is rejected.
class Functor f => BadLaw f where
  badLaw :: f a -> f a
  badLaw xs = xs === xs

-- A law must be an equation between applications of a function.
class Functor f => WorseLaw f where
  worseLaw :: f a -> () -> f a
  worseLaw xs = (\() -> fmap id xs) === (\() -> xs)

-- A law must be one equation, not a case split.
class Functor f => SplitLaw f where
  splitLaw :: Maybe (f a) -> Maybe (f a)
  splitLaw Nothing = Nothing === Nothing
  splitLaw (Just xs) = Just (fmap id xs) === Just xs

-- The law cannot be quoted with T.prop: it is assumed, not proved.
propOnLaw :: FunctorL f => f a -> f a
propOnLaw xs =
     fmap id xs --. T.prop 'functorId
 === xs

-- No FunctorL dictionary is in scope, so the law has nothing to stand
-- on.
lawWithoutDictionary :: Functor f => f a -> f a
lawWithoutDictionary xs =
     fmap id xs --. T.law 'functorId
 === xs

-- A helper that assumes the law at a dictionary variable: its rule is
-- conditional on the law holding for that dictionary.
viaLaw :: FunctorL f => f a -> f a
viaLaw xs =
     fmap id xs --. T.law 'functorId
 === xs

-- Empty instance: the class default states the law, it does not prove it.
data NoProof a = NoProof a

instance Functor NoProof where
  fmap f (NoProof x) = NoProof (f x)

instance FunctorL NoProof

-- A method defined without a chain carries no proof.
data Plain a = Plain a

instance Functor Plain where
  fmap f (Plain x) = Plain (f x)

instance FunctorL Plain where
  functorId x = x

-- A chain that proves other endpoints than the law's.
data Other a = Other a

instance Functor Other where
  fmap f (Other x) = Other (f x)

instance FunctorL Other where
  functorId xs =
       id xs --. T.def 'id
    === xs

-- A clause without a chain among clauses that carry chains.
data Maybe2 a = Nothing2 | Just2 a

instance Functor Maybe2 where
  fmap _ Nothing2   = Nothing2
  fmap g (Just2 x)  = Just2 (g x)

instance FunctorL Maybe2 where
  functorId Nothing2 =
       fmap id Nothing2 --. T.inst 'fmap
    === Nothing2
  functorId (Just2 x) = fmap id (Just2 x)

-- A class with its own method, so a law rule fires directly at the
-- concrete instance dictionary.
class BoxL f where
  boxMap :: (a -> b) -> f a -> f b
  boxId :: f a -> f a
  boxId xs = boxMap id xs === xs

-- A valid conditional helper: it assumes the law for its dictionary
-- argument, which becomes a condition of its rule.
boxViaLaw :: BoxL f => f a -> f a
boxViaLaw xs =
     boxMap id xs --. T.law 'boxId
 === xs

-- Using the law at the instance being proved, directly.
data BoxDirect a = BoxDirect a

instance BoxL BoxDirect where
  boxMap f (BoxDirect x) = BoxDirect (f x)
  boxId xs =
       boxMap id xs --. T.law 'boxId
    === xs

-- Using the law at the instance being proved through the conditional
-- helper.
data BoxLoop a = BoxLoop a

instance BoxL BoxLoop where
  boxMap f (BoxLoop x) = BoxLoop (f x)
  boxId xs =
       boxMap id xs --. T.prop 'boxViaLaw
    === xs

-- Two instances whose proofs use each other's law: neither can be
-- discharged first.
newtype BoxA a = BoxA (BoxB a)

newtype BoxB a = BoxB (BoxA a)

instance BoxL BoxA where
  boxMap f (BoxA x) = BoxA (boxMap f x)
  boxId (BoxA x) =
       boxMap id (BoxA x)      --. T.inst 'boxMap
    === BoxA (boxMap id x)     --. T.law 'boxId
    === BoxA x

instance BoxL BoxB where
  boxMap f (BoxB x) = BoxB (boxMap f x)
  boxId (BoxB x) =
       boxMap id (BoxB x)      --. T.inst 'boxMap
    === BoxB (boxMap id x)     --. T.law 'boxId
    === BoxB x
