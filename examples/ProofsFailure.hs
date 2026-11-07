{-# LANGUAGE TemplateHaskellQuotes #-}
module ProofsFailure where
import ProofBase
import Tactic qualified as T
import Prelude hiding ((.), id, ($), const, flip, Monad(..))

-- Intentional failures/rejections

class Applicative m => Monad m where
    (>>=) :: m a -> (a -> m b) -> m b
    return :: a -> m a

instance  Monad ((->) e)  where
  f  >>= k  = \r -> k (f r) r     -- (1)
  return  =  const

myConst :: a -> b -> a
myConst = const

monad2LawArrow_wrongDef :: (a -> a) -> (a -> a)
monad2LawArrow_wrongDef f =
     (f >>= return)           --. T.inst '(>>=)
 === (\r -> return  (f r) r)  --. T.inst 'return
 === (\r -> myConst (f r) r)    --. T.def 'myConst
 === (\r -> f r)              --. T.eta
 === f                        --. T.qed



class Functor m => AltMonad m where
  ret :: a -> m a
  joi :: m (m a) -> m a

(>=>..) :: AltMonad m => (a -> m b) -> (b -> m c) -> a -> m c
g >=>.. h = joi . fmap h . g

-- Постулаты для fish2_skipStep (в ProofsMonad2 mjfr2 тоже постулат,
-- composeLeftNeutral доказывается)
composeAssoc :: (b -> c) -> (a1 -> b) -> (a -> a1) -> a -> c
composeAssoc f g h =
     (.) f ((.) g h)             --. T.def '(.)
 === (\x -> f ((.) g h x))       --. T.def '(.)
 === (\x -> f (g (h x)))         --. T.reversed (T.def '(.))
 === (\x -> ((.) f g) (h x))     --. T.reversed (T.def '(.))
 === (.) ((.) f g) h

mjfr2 :: AltMonad m => m a -> m a
mjfr2 =
     (joi . fmap ret) --. T.postulate
 === id              --. T.qed

composeLeftNeutral :: (a -> b) -> a -> b
composeLeftNeutral f =
     (id . f) --. T.postulate
 === f       --. T.qed

fish2_skipStep :: AltMonad m => (a -> m b) -> a -> m b
fish2_skipStep k =
     (k >=>.. ret)             --. T.def '(>=>..)
 -- === (joi . (fmap ret . k))    --. T.prop 'composeAssoc
 === ((joi . fmap ret) . k)    --. T.prop 'mjfr2
 === (id . k)               --. T.prop 'composeLeftNeutral
 === k                      --. T.qed


{-
app1Law_cyrcle :: Applicative f => f a -> f a
app1Law_cyrcle as =
     pure id <*> as   --. T.prop 'a0_cyrcle
 === fmap id as       --. T.prop 'f1
 === id as            --. T.def 'id
 === as               --. T.qed


a0_cyrcle :: Applicative f => f a -> f a
a0_cyrcle as  =
     pure id <*> as  --. T.prop 'app1Law_cyrcle
 === as              --. T.reversed (T.inst 'fmap)
 === fmap id as      --. T.qed
-}
