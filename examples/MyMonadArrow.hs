{-# LANGUAGE TemplateHaskellQuotes #-}
module MyMonadArrow where
import ProofBase
import Tactic qualified as T
-- import Compose (composeAssoc, composeLeftNeutral)  -- Нужно только для пруфчекенга, живет в комментариях

import Prelude hiding ((.), id, ($), const, flip, Monad(..), map, concat, foldr, (++))

------------------------------------------------------------------
infixl 1 >>=

class Applicative m => Monad m where
    (>>=) :: m a -> (a -> m b) -> m b 
    return :: a -> m a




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