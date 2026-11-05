{-# LANGUAGE TemplateHaskellQuotes #-}
module ProofsFunctor where
import ProofBase
import Tactic qualified as T
-- import Compose (composeAssoc, composeLeftNeutral)  -- Нужно только для пруфчекенга, живет в комментариях
import Prelude hiding ((.), id, ($), const, flip, Functor(..), Applicative(..))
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
 
-- {- Maybe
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
-- Maybe -}

-- {- List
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
-- List -}


-- {- Either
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
-- Either -}


-- {- PAIRS
-- Pair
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
-- PAIRS -}

-- {- Arrow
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
 === (g . (h . f))         --. T.postulate --L (Def  '(.)) assoc
 === ((g . h) . f)         --. T.reversed (T.inst 'fmap)
 === fmap (g . h) f        --. T.qed
-- Arrow -}

-- {- CMPS
-- Cmps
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
-- CMPS -}

-- {- STATE
-- State

newtype State s a = State (s -> (s, a)) --{ runState :: s -> (s, a) }
runState :: State s a -> s -> (s, a)
runState (State f) a = f a

instance Functor (State s) where
  fmap :: (a -> b) -> State s a -> State s b
  fmap f (State g) = State (\s -> case g s of (s', a) -> (s', f a)) -- let (s', a) = g s in (s', f a))

-- {- STATE f1L
--functor1LawState ::  (e -> a) -> (e -> a)
functor1LawState :: State s b -> State s b
functor1LawState (State g) =
     fmap id (State g)                               --. T.inst 'fmap
 === State (\s -> case g s of (s', a) -> (s', id a)) --. T.def 'id
 === State (\s -> case g s of (s', a) -> (s', a))    --. T.postulate -- UNCASE??
 === State (\s -> g s)                               --. T.eta
 === State g                                         --. T.qed
-- STATE f1L -}

functor2LawState :: (b -> c) -> (a -> b) -> (e -> a) -> (e -> c)
functor2LawState g h f =
     (fmap g . fmap h) f   --. T.def '(.)
 === fmap g (fmap h f)     --. T.inst 'fmap
 === fmap g (h . f)        --. T.inst 'fmap
 === (g . (h . f))         --. T.postulate -- L (Def  '(.))
 === ((g . h) . f)         --. T.reversed (T.inst 'fmap)
 === fmap (g . h) f        --. T.qed

-- STATE -}

