{-# LANGUAGE TemplateHaskellQuotes #-}
module AllGoodExamples where

import ProofBase
import Tactic qualified as T

import Prelude hiding ((.), id, ($), const, flip, Functor(..), Applicative(..), Monad(..))

{-
Композиция (.) является моноидом с id в качестве нейтрального элемента

GHC.Internal.Base
Композиция определена как функция двух аргументов, поэтому она инлайнится на двух аргументах!!
{-# INLINE (.) #-}
-}
{-
(.)    :: (b -> c) -> (a -> b) -> a -> c
(.) f g = \x -> f (g x)

id                      :: a -> a
id x                    =  x

-- Доллар тоже функция одного аргумента!
-- {-# INLINE ($) #-}
($) :: forall repa repb (a :: TYPE repa) (b :: TYPE repb). (a -> b) -> a -> b
($) f = f

const                   :: a -> b -> a
const x _               =  x

flip :: forall repc a b (c :: TYPE repc). (a -> b -> c) -> b -> a -> c
flip f x y              =  f y x
-}

composeAssoc :: (c -> d) -> (b -> c) -> (a -> b) -> a -> d
composeAssoc f g h = 
     (f . (g . h))                   --. T.def '(.)
 === (\x -> f ((g . h) x))           --. T.def '(.)
 === (\x -> f ((\x' -> g (h x')) x)) --. T.beta 
 === (\x -> f (g (h x)))             --. T.beta 
 === (\x -> (\x' -> f (g x')) (h x)) --. T.reversed (T.def '(.))
 === (\x -> (f . g) (h x))           --. T.reversed (T.def '(.))
 === ((f . g) . h)                   --. T.qed

composeLeftNeutral :: (a -> b) -> a -> b
composeLeftNeutral f =
     (id . f)          --. T.def '(.)
 === (\x -> id (f x))  --. T.def 'id
 === (\x -> f x)       --. T.eta
 === f                 --. T.qed

composeRightNeutral :: (a -> b) -> a -> b
composeRightNeutral f =
     (f . id)          --. T.def '(.)
 === (\x -> f (id x))  --. T.def 'id
 === (\x -> f x)       --. T.eta
 === f                 --. T.qed

{-
несколько версий, иллюстрирующих разные  (по степени бесточечности) способы записи одной и той же теоремы
-}
{- flip . flip === id -}
flipFlipIsId :: (a -> b -> c) -> a -> b -> c
flipFlipIsId  = 
     (flip . flip)                         --. T.def '(.) 
 === (\f -> flip (flip f))                 --. T.reversed (T.eta)
 === (\f -> \x -> flip (flip f) x)         --. T.reversed (T.eta)
 === (\f -> \x -> \y -> flip (flip f) x y) --. T.def 'flip
 === (\f -> \x -> \y -> flip f y x)        --. T.def 'flip
 === (\f -> \x -> \y -> f x y)             --. T.eta
 === (\f -> \x -> f x)                     --. T.eta
 === (\f -> f)                             --. T.reversed (T.def 'id)
 === (\f -> id f)                          --. T.eta
 === id                                    --. T.qed

{- forall f x y. flip (flip f) x y === f x y -}
flipFlipIsId' :: (a -> b -> c) -> a -> b -> c
flipFlipIsId' f x y  = 
     flip (flip f) x y  --. T.def 'flip
 === flip f y x         --. T.def 'flip
 === f x y              --. T.qed









 ---------------------------------------------------
-- FunctorLaws

{-
fmap id = id   -- (1 Functor Law)

fmap g . fmap h = fmap (g . h)
-}
class Functor f where 
  fmap :: (a -> b) -> f a -> f b

f1 :: Functor f => f a -> f a
f1  =
     fmap id  --. T.postulate
 === id       --. T.qed

f2 :: Functor f => (b -> c) -> (a -> b) ->  f a -> f c
f2 g h  =
     (fmap g . fmap h) --. T.postulate
 === (fmap (g . h))    --. T.qed


 {-
 Докажите, что второй закон функтора следует из первого, используя свободную теорему для произвольной fm :: (a -> b) -> f a -> f b

g . h = h' . g'  => fmap g . fm h = fm h' . fmap g'

Полагая  h' = id  и  g' = g . h , обнаруживаем, что посылка выполнена

g . h = id . (g . h)

откуда 

fmap g . fm h = fm id . fmap (g . h)
 
 -}

fmapFREE :: Functor f => (forall a b. (a -> b) -> f a -> f b) 
              -> (b -> c) -> (a -> b) -> f a -> f c
fmapFREE fm g h = 
    (fmap g . fm h)          --. T.postulate
 === (fm id . fmap (g . h))  --. T.qed

f2fromf1 :: Functor f => (b -> c) -> (a -> b) -> f a -> f c
f2fromf1 g h =
     (fmap g . fmap h)               --. T.prop 'fmapFREE
 === (fmap id . fmap (g . h))        --. T.prop 'f1
 === (id . fmap (g . h))             --. T.def '(.)
 === (\xs -> id (fmap (g . h) xs))   --. T.def 'id
 === (\xs -> fmap (g . h) xs)        --. T.eta
 === (fmap (g . h))                  --. T.qed
 
-------------------------------------------------------
instance Functor Maybe where
  fmap _ Nothing  = Nothing     -- L (Inst 'fmap)
  fmap g (Just a) = Just (g a)  -- L (Inst 'fmap)


-- Maybe
functor1LawMaybe :: Maybe a -> Maybe a
functor1LawMaybe Nothing =  
     fmap id Nothing  --. T.inst 'fmap
 === Nothing          --. T.qed
functor1LawMaybe (Just a) =
     fmap id (Just a) --. T.inst 'fmap
 === Just (id a)      --. T.def 'id
 === Just a           --. T.qed

functor2LawMaybe :: (b -> c) -> (a -> b) -> Maybe a -> Maybe c
functor2LawMaybe g h Nothing =
     ((fmap g . fmap h) Nothing) --. T.def '(.)
 === fmap g (fmap h Nothing)     --. T.inst 'fmap
 === fmap g Nothing              --. T.inst 'fmap
 === Nothing                     --. T.reversed (T.inst 'fmap)
 === (fmap (g . h) Nothing)      --. T.qed
functor2LawMaybe g h (Just a) =
     (fmap g . fmap h) (Just a) --. T.def '(.)
 === fmap g (fmap h (Just a))   --. T.inst 'fmap
 === fmap g (Just (h a))        --. T.inst 'fmap
 === Just (g (h a))             --. T.reversed (T.def '(.))
 === Just ((g . h) a)           --. T.reversed (T.inst 'fmap)
 === fmap (g . h) (Just a)      --. T.qed



instance Functor [] where
  fmap _ []  = []     -- L (Inst 'fmap)
  fmap g (x:xs) = (g x) : fmap g xs -- L (Inst 'fmap)

 -- List
functor1LawList :: [a] -> [a]
functor1LawList [] =
     fmap id []  --. T.inst 'fmap
 === []          --. T.qed
functor1LawList (x:xs) =
     fmap id  (x:xs)       --. T.inst 'fmap
 === (id x : (fmap id xs)) --. T.def 'id
 === (x : fmap id xs)      --. T.postulate -- (IH)
 === (x : xs)              --. T.qed

functor2LawList :: (b -> c) -> (a -> b) -> [a] -> [c]
functor2LawList g h [] =
     (fmap g . fmap h) []  --. T.def '(.)
 === fmap g (fmap h [])   --. T.inst 'fmap
 === fmap g []            --. T.inst 'fmap
 === []                   --. T.reversed (T.inst 'fmap)
 === fmap (g . h) []      --. T.qed
functor2LawList g h (x:xs) =
     (fmap g . fmap h) (x:xs)         --. T.def '(.)
 === fmap g (fmap h (x:xs))           --. T.inst 'fmap
 === fmap g ((h x) : (fmap h xs))     --. T.inst 'fmap
 === (g (h x) : (fmap g (fmap h xs))) --. T.reversed (T.def '(.))
 === (g (h x) : (fmap g . fmap h) xs) --. T.postulate -- (IH)
 === (g (h x) : (fmap (g . h) xs))    --. T.reversed (T.def '(.))
 === ((g . h) x : (fmap (g . h) xs))  --. T.reversed (T.inst 'fmap)
 === fmap (g . h) (x:xs)              --. T.qed

-- {- BLOCK EITHER
instance Functor (Either a) where
  fmap _ (Left a)  = Left  a     -- L (Inst 'fmap)
  fmap g (Right a) = Right (g a)  -- L (Inst 'fmap)


functor1LawEither :: Either e a -> Either e a
functor1LawEither (Left e) =
     fmap id (Left e)  --. T.inst 'fmap
 === Left e            --. T.qed
functor1LawEither (Right a) =
     fmap id (Right a) --. T.inst 'fmap
 === Right (id a)      --. T.def 'id
 === Right a           --. T.qed

functor2LawEither :: (b -> c) -> (a -> b) -> Either e a -> Either e c
functor2LawEither g h (Left e) =
     (fmap g . fmap h) (Left e)  --. T.def '(.)
 === fmap g (fmap h (Left e))    --. T.inst 'fmap
 === fmap g (Left e)             --. T.inst 'fmap
 === Left e                      --. T.reversed (T.inst 'fmap)
 === fmap (g . h) (Left e)       --. T.qed
functor2LawEither g h (Right a) =
     (fmap g . fmap h) (Right a) --. T.def '(.)
 === fmap g (fmap h (Right a))   --. T.inst 'fmap
 === fmap g (Right (h a))        --. T.inst 'fmap
 === Right (g (h a))             --. T.reversed (T.def '(.))
 === Right ((g . h) a)           --. T.reversed (T.inst 'fmap)
 === fmap (g . h) (Right a)      --. T.qed
-- BLOCK EITHER -}


-- {- BLOCK Pair
instance Functor ((,) a) where
  fmap g (a, b)  = (a, g b)     -- L (Inst 'fmap)

functor1LawPair ::  (s, a) -> (s, a)
functor1LawPair (s, a) =
     fmap id (s, a) --. T.inst 'fmap
 === (s, id a)      --. T.def 'id
 === (s, a)         --. T.qed

functor2LawPair :: (b -> c) -> (a -> b) -> (s, a) -> (s, c)
functor2LawPair g h (s, a) =
     (fmap g . fmap h) (s, a) --. T.def '(.)
 === fmap g (fmap h (s, a))   --. T.inst 'fmap
 === fmap g (s, (h a))        --. T.inst 'fmap
 === (s, g (h a))             --. T.reversed (T.def '(.))
 === (s, (g . h) a)           --. T.reversed (T.inst 'fmap)
 === fmap (g . h) (s, a)      --. T.qed
-- BLOCK PAIR -}

 -- Arrow
instance Functor ((->) e) where
  fmap  = (.)     -- L (Inst 'fmap)

functor1LawArrow ::  (e -> a) -> (e -> a)
functor1LawArrow f =
     fmap id f          --. T.inst 'fmap
 === (id . f)           --. T.def '(.)
 === (\x -> id (f x))   --. T.def 'id
 === (\x -> f x)        --. T.eta
 === f                  --. T.qed

functor2LawArrow :: (b -> c) -> (a -> b) -> (e -> a) -> (e -> c)
functor2LawArrow g h f =
     (fmap g . fmap h) f   --. T.def '(.)
 === fmap g (fmap h f)     --. T.inst 'fmap
 === fmap g (h . f)        --. T.inst 'fmap
 === (g . (h . f))         --. T.prop 'composeAssoc
 === ((g . h) . f)         --. T.reversed (T.inst 'fmap)
 === fmap (g . h) f        --. T.qed


-- {- BLOCK CMPS
newtype Cmps f g x = Cmps (f (g x))  deriving (Eq, Show)
getCmps :: Cmps f g x -> f (g x)
getCmps (Cmps x) = x

instance (Functor f, Functor g) => Functor (Cmps f g) where
  fmap :: (Functor f, Functor g) => (a -> b) -> Cmps f g a -> Cmps f g b
  fmap f (Cmps xss) = Cmps (fmap (fmap f) xss)

functor1LawCmps :: (Functor f, Functor g) => Cmps f g b -> Cmps f g b
functor1LawCmps (Cmps xss) =
      fmap id (Cmps xss)         --. T.inst 'fmap
  === Cmps (fmap (fmap id) xss)  --. T.prop 'f1
  === Cmps (fmap id xss)         --. T.prop 'f1
  === Cmps (id xss)              --. T.def 'id
  === Cmps xss                   --. T.qed

functor2LawCmps ::  (Functor f, Functor g) => (b -> c) -> (a -> b) -> Cmps f g a -> Cmps f g c
functor2LawCmps h1 h2 (Cmps xss) =
      (fmap h1 . fmap h2) (Cmps xss)               --. T.def '(.)
  === fmap h1 (fmap h2 (Cmps xss))                 --. T.inst 'fmap
  === fmap h1 (Cmps (fmap (fmap h2) xss))          --. T.inst 'fmap
  === Cmps (fmap (fmap h1) (fmap (fmap h2) xss))   --. T.reversed (T.def '(.))
  === Cmps ((fmap (fmap h1) . fmap (fmap h2)) xss) --. T.prop 'f2
  === Cmps (fmap (fmap h1 . fmap h2) xss)          --. T.prop 'f2
  === Cmps (fmap (fmap (h1 . h2)) xss)             --. T.reversed (T.inst 'fmap)
  === fmap (h1 . h2) (Cmps xss)                    --. T.qed
-- BLOCK CMPS -}


-- {- BLOCK STATE
    -- State

newtype State s a = State (s -> (s, a)) --{ runState :: s -> (s, a) }
runState :: State s a -> s -> (s, a)
runState (State f) a = f a

instance Functor (State s) where
  fmap :: (a -> b) -> State s a -> State s b
  fmap f (State g) = State (\s -> case g s of (s', a) -> (s', f a)) -- let (s', a) = g s in (s', f a))

{- BLOCK STATE F1L
    --functor1LawState ::  (e -> a) -> (e -> a)
    functor1LawState :: State s b -> State s b
    functor1LawState (State g) =
        fmap id (State g)                               --. T.inst 'fmap
    === State (\s -> case g s of (s', a) -> (s', id a)) --. T.def 'id
    === State (\s -> case g s of (s', a) -> (s', a))    --. T.postulate -- UNCASE??
    === State (\s -> g s)                               --. T.eta
    === State g                                         --. T.qed
BLOCK STATE F1L -}

functor2LawState :: (b -> c) -> (a -> b) -> (e -> a) -> (e -> c)
functor2LawState g h f =
      (fmap g . fmap h) f   --. T.def '(.)
  === fmap g (fmap h f)     --. T.inst 'fmap
  === fmap g (h . f)        --. T.inst 'fmap
  === (g . (h . f))         --. T.postulate --L (Def  '(.))
  === ((g . h) . f)         --. T.reversed (T.inst 'fmap)
  === fmap (g . h) f        --. T.qed
-- BLOCK STATE -}










-----------------------------------
-- Aplicative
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



{- APPLICATIVE CMPS
    ---------------------------------------------------
    -- Cmps (Определен в ProofsFunctor)
    {-
    newtype Cmps f g x = Cmps (f (g x))

    instance (Functor f, Functor g) => Functor (Cmps f g) where
    fmap :: (Functor f, Functor g) => (a -> b) -> Cmps f g a -> Cmps f g b
    fmap f (Cmps xss) = Cmps (fmap (fmap f) xss)

    -}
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
    === Cmps (fmap (<*>) (pure (pure g)) <*> ass)     --. T.prop 'a0
    === Cmps (pure (<*>) <*> (pure (pure g)) <*> ass) --. T.prop 'a3
    === Cmps (pure ((<*>) (pure g)) <*> ass)          --. T.eta
    === Cmps (pure (\z -> pure g <*> z) <*> ass)      --. T.prop 'a0
    === Cmps (pure (\z -> fmap g z) <*> ass)          --. T.eta
    === Cmps (pure (fmap g) <*> ass)                  --. T.prop 'a0
    === Cmps (fmap (fmap g) ass)                      --. T.inst 'fmap
    === fmap g (Cmps ass)                             --. T.qed

    {-
    (2) interchange
    g <*> pure a = pure ($ a) <*> g
    -}
    app2LawCmps :: (Applicative f, Applicative g) => Cmps f g (a -> b) -> a -> Cmps f g b
    app2LawCmps (Cmps gss) a =
        Cmps gss <*> pure a                                          --. T.inst 'pure
    === Cmps gss <*> Cmps (pure (pure a))                            --. T.inst '(<*>)
    === Cmps (fmap (<*>) gss <*> pure (pure a))                      --. T.prop 'a0
    === Cmps (pure (<*>) <*> gss <*> pure (pure a))                  --. T.prop 'a2
    === Cmps (pure ($ (pure a)) <*> (pure (<*>) <*> gss))            --. T.prop 'a4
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
    === Cmps (pure (pure (g a)))                              --. T.inst 'pure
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

APPLICATIVE CMPS -}









-------------------------------
-- ProofsMonad

infixl 1 >>=

class Applicative m => Monad m where
    (>>=) :: m a -> (a -> m b) -> m b 
    return :: a -> m a

-- MonadLaws
{-
return a >>= k  ===  k a                     -- 1 Monad Law
m >>= return    ===  m                       -- 2 Monad Law
m >>= k >>= k'  ===  m >>= \x -> k x >>= k'  -- 3 Monad Law
-}
-- postulates (это не доказывается, а является частью определения монады)
m1 :: Monad m => a -> (a -> m b) -> m b
m1 a k =
     (return a >>= k) --. T.postulate
 === k a              --. T.qed

m2 :: Monad m => m a -> m a
m2 m =
     (m >>= return)    --. T.postulate
 === m                 --. T.qed

m3 :: Monad m => m a -> (a -> m b) -> (b -> m c) -> m c
m3 m k k' =
     (m >>= k >>= k')         --. T.postulate
 === (m >>= \x -> k x >>= k') --. T.qed

{-
Покажите, что каждая монада - это функтор. 
Для этого выразите fmap через (>>=) и return:
-}
liftM :: Monad m => (a -> b) -> m a -> m b
liftM f m  =  m >>= return . f
--liftM f xs  =  xs >>= \x -> return (f x)
-- Control.Monad.liftM
{-
Для полноценного доказательства следует еще проверить выполнение законов класса Functor.
-}
{-
1 Functor law
forall xs. liftM id m == m
-}
theoremFunctor1 :: Monad m => m b -> m b
theoremFunctor1 m =
      liftM id m                    --. T.def 'liftM
  === (m >>= return . id)           --. T.def '(.)
  === (m >>= \x -> return (id x))   --. T.def 'id
  === (m >>= \x -> return x)        --. T.eta
  === (m >>= return)                --. T.prop 'm2
  === m                             --. T.qed
{-
2 Functor law
forall f g m. liftM (f . g) m == liftM f (liftM g m)
-}
theoremFunctor2 :: Monad m => (b -> c) -> (a -> b) -> m a -> m c
theoremFunctor2 f g m =
      liftM f (liftM g m)                           --. T.def 'liftM
  === liftM f (m >>= return . g)                    --. T.def 'liftM
  === ((m >>= return . g) >>= return . f)           --. T.prop 'm3
  === (m >>= \x -> (return . g) x >>= return . f)   --. T.def '(.)
  === (m >>= \x -> return (g x) >>= return . f)     --. T.prop 'm1
  === (m >>= \x -> (return . f) (g x))              --. T.reversed (T.def '(.))
  === (m >>= \x -> ((return . f) . g) x)            --. T.eta
  === (m >>= (return . f) . g)                      --. T.reversed (T.prop 'composeAssoc) -- [Compose.composeAssoc]
  === (m >>= return . (f . g))                      --. T.reversed (T.def 'liftM)
  === (liftM (f . g) m)                             --. T.qed


-----------------------------------------------------------------------------------
{-
Покажите, что каждая монада --- это аппликативный функтор. 
Для этого выразите (<*>) :: Applicative f => f (a -> b) -> f a -> f b
на языке монад:
-}
(<*>..) :: Monad m => m (a -> b) -> m a -> m b
fs <*>.. xs = fs >>= \f -> liftM f xs -- см. liftM выше
{-
Для полноценного доказательства следует еще проверить выполнение законов класса Applicative.
-}
{-
0 Applicative law
forall g xs. liftM g xs == return g <*>.. xs
-}
theoremApplicative0 :: Monad m => (a -> b) -> m a -> m b
theoremApplicative0 g xs =
      return g <*>.. xs                --. T.def '(<*>..)
  === (return g >>= \f -> liftM f xs)  --. T.prop 'm1
  === (\f -> liftM f xs) g             --. T.beta
  === liftM g xs                       --. T.qed

{-
1 Applicative law (Identity)
forall xs. return id <*>.. xs  == xs
-}
theoremApplicative1 :: Monad m => m b -> m b
theoremApplicative1 xs =
      return id <*>.. xs                 --. T.def '(<*>..)
  === (return id >>= \f -> liftM f xs)   --. T.prop 'm1
  === (\f -> liftM f xs) id              --. T.beta
  === liftM id xs                        --. T.prop 'theoremFunctor1
  === xs                                 --. T.qed

{-
2 Applicative law (Homomorphism)
forall g x. return g <*>.. return x == return (g x)
-}
theoremApplicative2 :: Monad m => (a -> b) ->  a -> m b
theoremApplicative2 g x =
      return g <*>.. return x                  --. T.def '(<*>..)
  === (return g >>= \f -> liftM f (return x))  --. T.prop 'm1
  === (\f -> liftM f (return x)) g             --. T.beta
  === liftM g (return x)                       --. T.def 'liftM
  === (return x >>= return . g)                --. T.prop 'm1
  === (return . g) x                           --. T.def '(.)
  === return (g x)                             --. T.qed


{-
3 Applicative law (Interchange)
forall fs x. fs <*>.. return x  ===  return ($ x) <*>.. fs
-}
theoremApplicative3 :: Monad m => m (a -> b) -> a -> m b
theoremApplicative3 fs x =
      (fs <*>.. return x)           --. T.prop 'lemma1_tha3
  === (fs >>= \f -> return (f x))   --. T.reversed (T.prop 'lemma2_tha3)
  === (return ($ x) <*>.. fs)       --. T.qed

lemma1_tha3 :: Monad m => m (a -> b) -> a -> m b
lemma1_tha3 fs x = -- left hand side transformation
        (fs <*>.. return x)                       --. T.def '(<*>..)
    === (fs >>= \f -> liftM f (return x))         --. T.def 'liftM
    === (fs >>= \f -> return x >>= return . f)    --. T.prop 'm1
    === (fs >>= \f -> (return . f) x)             --. T.def '(.)
    === (fs >>= \f -> return (f x))               --. T.qed

lemma2_tha3 :: Monad m => m (a -> b) -> a -> m b
lemma2_tha3 fs x = -- right hand side transformation
        (return ($ x) <*>.. fs)               --. T.def '(<*>..)
    === (return ($ x) >>= \f -> liftM f fs)   --. T.prop 'm1
    === (\f -> liftM f fs) ($ x)              --. T.beta
    === (liftM ($ x) fs)                      --. T.def 'liftM
    === (fs >>= return . ($ x))               --. T.def '(.)
    === (fs >>= \f -> return (($ x) f))       --. T.def '($)
    === (fs >>= \f -> return (f x))           --. T.qed
{-
4 Applicative law (Composition)
forall us vs xs. return (.) <*>.. us <*>.. vs <*>.. xs  ==  us <*>.. (vs <*>.. xs)
-}
theoremApplicative4 :: Monad m => m (b -> c) -> m (a -> b) -> m a -> m c
theoremApplicative4 us vs xs =
      (return (.) <*>.. us <*>.. vs <*>.. xs)      --. T.prop 'lemma1_tha4
  === (us >>= \u -> vs >>= \v -> liftM (u . v) xs) --. T.reversed (T.prop 'lemma2_tha4)
  === (us <*>.. (vs <*>.. xs))                     --. T.qed

lemma1_tha4 :: Monad m => m (b -> c) -> m (a -> b) -> m a -> m c
lemma1_tha4 us vs xs = -- left hand side transformation
        (return (.) <*>.. us <*>.. vs <*>.. xs)                              --. T.def '(<*>..)
    === ((return (.) >>= \c -> liftM c us) <*>.. vs <*>.. xs)                --. T.prop 'm1
    === ((\c -> liftM c us) (.) <*>.. vs <*>.. xs)                           --. T.beta
    === (liftM (.) us <*>.. vs <*>.. xs)                                     --. T.def 'liftM
    === ((us >>= return . (.)) <*>.. vs <*>.. xs)                            --. T.def '(<*>..)
    === (((us >>= return . (.)) >>= \r -> liftM r vs) <*>.. xs)              --. T.prop 'm3 
    === ((us >>= \u -> (return . (.)) u >>= \r -> liftM r vs) <*>.. xs)      --. T.def '(.)
    === ((us >>= \u -> return (u .) >>= \r -> liftM r vs) <*>.. xs)          --. T.prop 'm1
    === ((us >>= \u -> (\r -> liftM r vs) (u .)) <*>.. xs)                   --. T.beta
    === ((us >>= \u -> liftM (u .) vs) <*>.. xs)                             --. T.def 'liftM
    === ((us >>= \u -> vs >>= return . (u .)) <*>.. xs)                      --. T.def '(<*>..)
    === ((us >>= \u -> vs >>= return . (u .)) >>= \f -> liftM f xs)          --. T.prop 'm3
    === (us >>= \u -> vs >>= return . (u .) >>= \f -> liftM f xs)            --. T.prop 'm3 
    === (us >>= \u -> vs >>= \v -> (return . (u .)) v >>= \f -> liftM f xs)  --. T.def '(.)
    === (us >>= \u -> vs >>= \v -> return  (u . v) >>= \f -> liftM f xs)     --. T.prop 'm1
    === (us >>= \u -> vs >>= \v ->  (\f -> liftM f xs) (u . v))              --. T.beta
    === (us >>= \u -> vs >>= \v ->  liftM (u . v) xs)                        --. T.qed

lemma2_tha4 :: Monad m => m (b -> c) -> m (a -> b) -> m a -> m c
lemma2_tha4 us vs xs = -- right hand side transformation
        (us <*>.. (vs <*>.. xs))                                   --. T.def '(<*>..)
    === (us >>= \u -> liftM u (vs <*>.. xs))                       --. T.def '(<*>..)
    === (us >>= \u -> liftM u (vs >>= \v -> liftM v xs))           --. T.def 'liftM
    === ((us >>= \u -> (vs >>= \v -> liftM v xs) >>= return . u))  --. T.prop 'm3
    === ((us >>= \u -> vs >>= \v -> liftM v xs >>= return . u))    --. T.reversed (T.def 'liftM)
    === (us >>= \u -> vs >>= \v -> liftM u (liftM v xs))           --. T.prop 'theoremFunctor2
    === (us >>= \u -> vs >>= \v -> liftM (u . v) xs)               --. T.qed


--------------------------------------------
-- Законы класса Monad

{-
Покажите, что из законов класса типов Monad 

return a >>= k   ==  k a                     -- m1
m >>= return     ==  m                       -- m2
(m >>= v) >>= w  ==  m >>= (\x -> v x >>= w) -- m3

следует, что стрелки Клейсли образуют моноид относительно операции их композиции (>=>)
c return в качестве нейтрального элемента. Иными словами докажите, что верны равенства

return >=> k     ==  k
k >=> return     ==  k
(u >=> v) >=> w  ==  u >=> (v >=> w)
-}

-- Определение рыбки через >>=
(>=>) :: Monad m => (a -> m b) -> (b -> m c) -> a -> m c
g >=> h = \x -> g x >>= h

-- forall k. return >=> k  ==  k
fishLeftNeutral :: Monad m => (a -> m b) -> a -> m b
fishLeftNeutral k =
      (return >=> k)          --. T.def '(>=>)
 === (\a -> return a >>= k)   --. T.prop 'm1
 === (\a -> k a)              --. T.eta
 === k                        --. T.qed

-- forall k. k >=> return  ==  k
fishRightNeutral :: Monad m => (a -> m b) -> a -> m b
fishRightNeutral k =
     (k >=> return)           --. T.def '(>=>)
 === (\a -> k a >>= return)   --. T.prop 'm2
 === (\a -> k a)              --. T.eta
 === k                        --. T.qed

-- forall u v w. (u >=> v) >=> w  ==  u >=> (v >=> w)
fishAssoc :: Monad m => (a -> m b) -> (b -> m c) -> (c -> m d) -> a -> m d
fishAssoc u v w =
     ((u >=> v) >=> w)                    --. T.def '(>=>)
 === (\a -> (u >=> v) a >>= w)            --. T.def '(>=>)
 === (\a -> (\a' -> u a' >>= v) a >>= w)  --. T.beta
 === (\a -> (u a >>= v) >>= w)            --. T.prop 'm3
 === (\a -> u a >>= \b -> v b >>= w)      --. T.reversed (T.def '(>=>))
 === (\a -> u a >>= (v >=> w))            --. T.reversed (T.def '(>=>))
 === (u >=> (v >=> w))                    --. T.qed

-----------------------------------------------------

{-
Покажите, что законы

join . return       ==  id           -- mjfr1
join . fmap return  ==  id           -- mjfr2
join . fmap join    ==  join . join  -- mjfr3

следуют из законов класса типов Monad

return a >>= k   ==  k a                     --. T.prop 'm1
m >>= return     ==  m                       --. T.prop 'm2
(m >>= v) >>= w  ==  m >>= (\x -> v x >>= w) --. T.prop 'm3

используя реализации join через (>>=) и liftM через (>>=) и return.
-- 
join x  =  x >>= id 
liftM f xs  =  xs >>= return . f 
-}

join :: Monad m => m (m a) -> m a
join x  =  x >>= id 


--- (TODO если потом этим пользоваться как теоремой, то нужно научиться как-то экстрагировать отсюда эта-редуцированную версию)
--  join . return === id  -- :: m a -> m a
mjfr1 :: Monad m => m a -> m a
mjfr1 xs = 
     (join . return) xs   --. T.def '(.)
 === join (return xs)     --. T.def 'join
 === (return xs >>= id)   --. T.prop 'm1
 === id xs                --. T.qed

---
--   join . fmap return === id  -- :: m a -> m a
mjfr2 :: Monad m => m a -> m a
mjfr2 xs = 
     ((join . liftM return) xs)                --. T.def '(.)
 === (join (liftM return xs))                  --. T.def 'join
 === (liftM return xs >>= id)                  --. T.def 'liftM
 === (xs >>= return . return >>= id)           --. T.prop 'm3
 === (xs >>= \x -> (return . return) x >>= id) --. T.def '(.)
 === (xs >>= \x -> return (return x) >>= id)   --. T.prop 'm1
 === (xs >>= \x -> id (return x))              --. T.def 'id
 === (xs >>= \x -> return x)                   --. T.eta
 === (xs >>= return)                           --. T.prop 'm2
 === xs                                        --. T.reversed (T.def 'id)
 === id xs                                     --. T.qed

---
--  join . fmap join  ===  join . join  -- :: m (m (m a)) -> m a
mjfr3 :: Monad m => m (m (m a)) -> m a
mjfr3 x3s = 
     ((join . liftM join) x3s)                      --. T.def '(.)
 === (join (liftM join x3s))                        --. T.def 'liftM
 === (join (x3s >>= return . join))                 --. T.def 'join
 === (x3s >>= return . join >>= id)                 --. T.prop 'm3
 === ((x3s >>= \x2s -> (return . join) x2s >>= id)) --. T.def '(.)
 === (x3s >>= \x2s -> return (join x2s) >>= id)     --. T.prop 'm1
 === (x3s >>= \x2s -> id (join x2s))                --. T.def 'id
 === (x3s >>= \x2s -> join x2s)                     --. T.def 'join
 === (x3s >>= \x2s -> x2s >>= id)                   --. T.reversed (T.def 'id)
 === (x3s >>= \x2s -> id x2s >>= id)                --. T.reversed (T.prop 'm3)
 === (x3s >>= id >>= id)                            --. T.reversed (T.def 'join)
 === (join x3s >>= id)                              --. T.reversed (T.def 'join)
 === (join (join x3s))                              --. T.reversed (T.def '(.))
 === ((join . join) x3s)                            --. T.qed





----------------------------------------------------
----------------------------------------------------
-- Concrete Monad Laws
{-
return a >>= k  ===  k a                     -- 1 Monad Law
m >>= return    ===  m                       -- 2 Monad Law
m >>= k >>= k'  ===  m >>= \x -> k x >>= k'  -- 3 Monad Law
-}

-- Maybe (TODO для пруфчекинга типы и их инстансы надо выписывать явно или иметь встроенный псевдобиблиотечный референс)
-- {-
instance  Monad Maybe  where
  Just x  >>= k  =  k x     -- (1)
  Nothing >>= _  =  Nothing -- (2)

  return  =  Just
-- -}


-- forall a k . return a >>= k === k a
monad1LawMaybe :: a -> (a -> Maybe b) -> Maybe b
monad1LawMaybe a k =
     (return a >>= k)  --. T.inst 'return
 === (Just a >>= k)    --. T.inst '(>>=)
 === k a               --. T.qed

-- forall m . m >>= return === m  
monad2LawMaybe ::  Maybe a -> Maybe a
monad2LawMaybe (Just a) =
     (Just a >>= return)   --. T.inst '(>>=)
 === return a              --. T.inst 'return
 === Just a                --. T.qed
monad2LawMaybe Nothing =
     (Nothing >>= return)  --. T.inst '(>>=)
 === Nothing               --. T.qed

-- forall m k k' . m >>= k >>= k'  ===  m >>= \x -> k x >>= k'
monad3LawMaybe ::  Maybe a -> (a -> Maybe b) -> (b -> Maybe c) -> Maybe c
monad3LawMaybe (Just a) k k' =
     (Just a >>= \x -> k x >>= k')  --. T.inst '(>>=)
 === ((\x -> k x >>= k') a)         --. T.beta
 === (k a >>= k')                   --. T.reversed (T.inst '(>>=))
 === ((Just a >>= k) >>= k')        --. T.qed
monad3LawMaybe Nothing k k' =
     (Nothing >>= \x -> k x >>= k') --. T.inst '(>>=)
 === Nothing                        --. T.reversed (T.inst '(>>=))
 === (Nothing >>= k')               --. T.reversed (T.inst '(>>=))
 === ((Nothing >>= k) >>= k')       --. T.qed     





instance  Monad ((->) e)  where
  f  >>= k  = \r -> k (f r) r     -- (1)
  return  =  const
-- -}

-- {- AAAAA-3
-- forall a k . return a >>= k === k a
monad1LawArrow :: a -> (a -> (c -> b)) -> (c -> b)
monad1LawArrow a k =
     (return a >>= k)  --. T.inst 'return
 === (const a >>= k)   --. T.inst '(>>=)
 === (\r -> k (const a r) r)   --. T.def 'const
 === (\r -> k a r)     --. T.eta
 === k a               --. T.qed

-- forall m . m >>= return === m  
monad2LawArrow :: (a -> c) -> (a -> c)
monad2LawArrow f =
     (f >>= return)   --. T.inst '(>>=)
 === (\r -> return (f r) r)    --. T.inst 'return
 === (\r -> const (f r) r)    --. T.def 'const
 === (\r -> f r)    --. T.eta
 === f                --. T.qed

-- monad3LawMaybe ::  Maybe a -> (a -> Maybe b) -> (b -> Maybe c) -> Maybe c
-- forall m k k' . m >>= k >>= k'  ===  m >>= \x -> k x >>= k'
monad3LawArrow :: (d -> a) -> (a -> (d -> b)) -> (b -> (d -> c)) -> (d -> c)
monad3LawArrow f k k' =
     (f >>= (\x -> k x >>= k'))         --. T.inst '(>>=)
 === (\r -> (\x -> k x >>= k') (f r) r) --. T.beta
 === (\r -> (k (f r) >>= k') r)         --. T.inst '(>>=)
 === (\r -> (\u -> k' (k (f r) u) u) r) --. T.beta
 === (\r -> k' (k (f r) r) r)           --. T.beta
 === (\r -> k' ((\u -> k (f u) u) r) r) --. T.reversed (T.inst '(>>=))
 === (\r -> k' ((f >>= k) r) r)         --. T.reversed (T.inst '(>>=))
 === ((f >>= k) >>= k')                 --. T.qed



instance  Monad (Either e)  where
  Left e  >>= _  =  Left e     -- (1)
  Right r >>= k  =  k r -- (2)

  return  =  Right
-- -}


-- {- AAAAA-3
-- forall a k . return a >>= k === k a
monad1LawEither  :: a -> (a -> Either e b) -> Either e b
monad1LawEither  a k =
     (return a >>= k)  --. T.inst 'return
 === (Right a >>= k)    --. T.inst '(>>=)
 === k a               --. T.qed

-- forall m . m >>= return === m  
monad2LawEither  ::  Either e b -> Either e b
monad2LawEither  (Right a) =
     (Right a >>= return)   --. T.inst '(>>=)
 === return a               --. T.inst 'return
 === Right a                --. T.qed
monad2LawEither  (Left e) =
     (Left e >>= return)  --. T.inst '(>>=)
 === Left e               --. T.qed

-- forall m k k' . m >>= k >>= k'  ===  m >>= \x -> k x >>= k'
monad3LawEither  ::  Either e a -> (a -> Either e b) -> (b -> Either e c) -> Either e c
monad3LawEither  (Right a) k k' =
     (Right a >>= \x -> k x >>= k')  --. T.inst '(>>=)
 === ((\x -> k x >>= k') a)         --. T.beta
 === (k a >>= k')                   --. T.reversed (T.inst '(>>=))
 === ((Right a >>= k) >>= k')        --. T.qed
monad3LawEither  (Left e) k k' =
     (Left e >>= \x -> k x >>= k') --. T.inst '(>>=)
 === (Left e)                        --. T.reversed (T.inst '(>>=))
 === (Left e >>= k')               --. T.reversed (T.inst '(>>=))
 === ((Left e >>= k) >>= k')       --. T.qed     
-- AAAA-4 -}


------ Monad Alternative in file ProofsMonad2


