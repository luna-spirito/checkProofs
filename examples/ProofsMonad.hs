{-# LANGUAGE TemplateHaskellQuotes #-}
module ProofsMonad where
import ProofBase
import Tactic qualified as T
-- import Compose (composeAssoc, composeLeftNeutral)  -- Нужно только для пруфчекенга, живет в комментариях

import Prelude hiding ((.), id, ($), const, flip, Monad(..), map, concat, foldr, (++))

------------------------------------------------------------------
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
  === (m >>= (return . f) . g)                      --. T.postulate -- [Compose.composeAssoc]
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


-- {- AAAAA-3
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
-- AAAA-4 -}

 -- Lists (TODO тут понадобятся гипотезы индукции, это второй этап)

--  {-
instance Monad [] where
  (>>=) :: [a] -> (a -> [b]) -> [b]
  xs >>= k  =  concat (map k xs)
  
  return :: a -> [a]
  return a  =  a : []

-- определения функций над списками берем из Haskell Report 2010

map :: (a -> b) -> [a] -> [b]  
map f []     = []             -- (1)
map f (x:xs) = f x : map f xs -- (2)

concat :: [[a]] -> [a]  
concat xss = foldr (++) [] xss

foldr  :: (a -> b -> b) -> b -> [a] -> b  
foldr f z []     =  z                  -- (1)
foldr f z (x:xs) =  f x (foldr f z xs) -- (2)

(++) :: [a] -> [a] -> [a]  
[]     ++ ys = ys             -- (1)
(x:xs) ++ ys = x : (xs ++ ys) -- (2)
-- -}




{- AAAAA-1
-- forall xs . xs ++ [] === xs
lemmaAppendEmptyList :: [a] -> [a]
lemmaAppendEmptyList [] = 
     [] ++ []     --. T.def '(++)
 === []           --. T.qed
lemmaAppendEmptyList (x:xs) = 
     (x:xs) ++ [] --. T.def '(++)
 === x : xs ++ [] --. T.postulate -- IH
 === x : xs       --. T.qed

 -- forall as bs cs . as ++ (bs ++ cs) === (as ++ bs) ++ cs 
lemmaAppendListAssoc :: [a] -> [a] -> [a] -> [a]
lemmaAppendListAssoc [] bs cs =
     [] ++ (bs ++ cs) --. T.def '(++)
 === bs ++ cs         --. T.def '(++)
 === ([] ++ bs) ++ cs --. T.qed
lemmaAppendListAssoc (a:as) bs cs =
     (a : as) ++ (bs ++ cs)  --. T.def '(++)
 === a : as ++ (bs ++ cs)    --. T.postulate -- IH
 === a : (as ++ bs) ++ cs    --. T.def '(++)
 === (a : as ++ bs) ++ cs    --. T.def '(++)
 === ((a : as) ++ bs) ++ cs  --. T.qed

 {- три полезные лемм -}
 
-- forall k. [] >>= k === []
lemmaBindEmptyList :: (a -> [b]) -> [b]
lemmaBindEmptyList k =
     [] >>= k          --. T.inst '(>>=)
 === concat (map k []) --. T.def 'map
 === concat []         --. T.def 'concat
 === foldr (++) [] []  --. T.def 'foldr
 === []                --. T.qed

-- forall x xs k. x : xs >>= k  ===  k x ++ (xs >>= k) 
lemmaBindNonEmptyList :: [a] -> (a -> [b]) -> [b]
lemmaBindNonEmptyList (x:xs) k =
     x : xs >>= k                    --. T.inst '(>>=)
 === concat (map k (x:xs))           --. T.def 'map
 === concat (k x : map k xs)         --. T.def 'concat
 === foldr (++) [] (k x : map k xs)  --. T.def 'foldr
 === k x ++ foldr (++) [] (map k xs) --. T.def 'concat
 === k x ++ concat (map k xs)        --. T.inst '(>>=)
 === k x ++ concat (map k xs)        --. T.inst '(>>=)
 === k x ++ (xs >>= k)               --. T.qed

-- forall as bs k. as ++ bs >>= k  ===  (as >>= k) ++ (bs >>= k) 
lemmaAppendDistribBindList :: [a] -> [a] -> (a -> [b]) -> [b]
lemmaAppendDistribBindList [] bs k =
     [] ++ bs >>= k             --. T.def '(++)
 === bs >>= k                   --. T.def '(++)
 === [] ++ (bs >>= k)           --. T.prop 'lemmaBindEmptyList -- [lemmaBindEmptyList]
 === ([] >>= k) ++ (bs >>= k)   --. T.qed
lemmaAppendDistribBindList (a:as) bs k =
     (a : as) ++ bs >>= k              --. T.def '(++)
 === a : as ++ bs >>= k                --. T.prop 'lemmaBindNonEmptyList -- [lemmaBindNonEmptyList]
 === k a ++ (as ++ bs >>= k)           --. T.postulate -- IH   
 === k a ++ ((as >>= k) ++ (bs >>= k)) --. T.prop 'lemmaAppendListAssoc -- [lemmaAppendListAssoc]
 === (k a ++ (as >>= k)) ++ (bs >>= k) --. T.prop 'lemmaBindNonEmptyList -- [lemmaBindNonEmptyList]
 === (a : as >>= k) ++ (bs >>= k)      --. T.qed

-- forall a k . return a >>= k === k a
monad1LawList :: a -> (a -> [b]) -> [b]
monad1LawList a k =
     return a >>= k           --. T.inst 'return
 === a : [] >>= k             --. T.inst '(>>=)
 === concat (map k (a : []))  --. T.def 'map
 === concat (k a : map k [])  --. T.def 'map
 === concat (k a : [])        --. T.def 'concat
 === foldr (++) [] (k a : []) --. T.def 'foldr
 === k a ++ foldr (++) [] []  --. T.def 'foldr
 === k a ++ []                --. T.prop 'lemmaBindNonEmptyList -- [lemmaAppendEmptyList]
 === k a                      --. T.qed

-- forall m . m >>= return === m  
monad2LawList :: [a] -> [a]
monad2LawList [] =
     [] >>= return --. T.prop 'lemmaBindEmptyList -- [lemmaBindEmptyList]
 === []            --. T.qed
monad2LawList (x:xs) =
     x : xs >>= return           --  [lemmaBindNonEmptyList]
 === return x ++ (xs >>= return) -- IH
 === return x ++ xs              -- return
 === (x : []) ++ xs              --. T.def '(++)
 === x : [] ++ xs                --. T.def '(++)
 === x : xs

-- forall m k k' . m >>= k >>= k'  ===  m >>= \x -> k x >>= k'
monad3LawList ::  [a] -> (a ->[b]) -> (b -> [c]) -> [c]
monad3LawList [] k k' =
     [] >>= \x -> k x >>= k' -- [lemmaBindEmptyList]
 === []                      -- [lemmaBindEmptyList]
 === [] >>= k'               -- [lemmaBindEmptyList]
 === ([] >>= k) >>= k'
monad3LawList (x:xs) k k' =
     x : xs >>= \x -> k x >>= k'                       -- [lemmaBindNonEmptyList]
 === (\x -> k x >>= k') x ++ (xs >>= \x -> k x >>= k') --. T.beta
 === (k x >>= k') ++ (xs >>= \x -> k x >>= k')         -- IH
 === (k x >>= k') ++ ((xs >>= k) >>= k')               -- [lemmaAppendDistribBindList]
 === (k x ++ (xs >>= k)) >>= k'                        -- [lemmaBindNonEmptyList]
 === (x : xs >>= k) >>= k'

 -} -- AAAA2
