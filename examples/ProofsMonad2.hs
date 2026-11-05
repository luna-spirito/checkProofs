{-# LANGUAGE TemplateHaskellQuotes #-}
module ProofsMonad2 where
import ProofBase
import Tactic qualified as T
-- import Compose (composeAssoc, composeLeftNeutral)  -- Нужно только для пруфчекенга, живет в комментариях

import Prelude hiding ((.), id, ($), const, flip)

--------------------------------------------------------
class Functor m => AltMonad m where 
  ret :: a -> m a
  joi :: m (m a) -> m a

-- MonadLaws
{-
joi . ret       ==  id         -- (mjfr1)
joi . fmap ret  ==  id         -- (mjfr2)
joi . fmap joi  ==  joi . joi  -- (mjfr3)

fmap id         == id               -- (f1)
fmap (f . g)    ==  fmap f . fmap g -- (f2)
-}
-- postulates (это не доказывается, а является частью альтернативного определения монады)
mjfr1 :: AltMonad m => m a -> m a
mjfr1  =
     (joi . ret) --. T.postulate
 === id          --. T.qed

mjfr2 :: AltMonad m => m a -> m a
mjfr2 =
     (joi . fmap ret)  --. T.postulate
 === id                --. T.qed

mjfr3 :: AltMonad m => m (m (m a)) -> m a
mjfr3  = 
     (joi . fmap joi)  --. T.postulate
 === (joi . joi)       --. T.qed

mjfr3Short :: AltMonad m => m (m (m a)) -> m (m a)
mjfr3Short  = 
     (fmap joi)  --. T.postulate
 === (joi)       --. T.qed

f1 :: Functor m => m b -> m b
f1 = 
     fmap id   --. T.postulate
 === id        --. T.qed

f2 :: Functor f => (b -> c) -> (a -> b) -> f a -> f c
f2 f g = 
     (fmap (f . g))     --. T.postulate
 === (fmap f . fmap g)  --. T.qed

 {-
Выразите (>>=) через joi и fmap.
-}
bind :: AltMonad m => m a -> (a -> m b) ->  m b
--m >>=.. k = joi (fmap k m)
bind m k = (joi . fmap k) m


{-
Покажите, что законы класса типов Monad

ret a >>= k      ===  k a                     -- (m1)
m >>= ret        ===  m                       -- (m2)
(m >>= v) >>= w  ===  m >>= (\x -> v x >>= w) -- (m3)

следуют из законов 

joi . ret       ===  id         -- (mjfr1)
joi . fmap ret  ===  id         -- (mjfr2)
joi . fmap joi  ===  joi . joi  -- (mjfr3)

используя полученную ранее реализацию (>>=) через joi и fmap.

В преобразованиях можно использовать второй закон функторов

fmap (f . g)  =  fmap f . fmap g         -- (f2) 

и "свободные теоремы" для типов ret и joi

ret . f             = fmap f . ret   -- (FREE ret)
joi . fmap (fmap f) = fmap f . joi   -- (FREE joi)
-}

returnFREE :: Functor m => (forall a. a -> m a) -> (a -> b) -> a -> m b
returnFREE r f =  
     (fmap f . r) --. T.postulate
 === (r . f)      --. T.qed

joinFREE :: Functor m => (forall a. m (m a) -> m a) -> (a -> b) -> m (m a) -> m b
joinFREE j f =  
     (j . fmap (fmap f))  --. T.postulate
 === (fmap f . j)         --. T.qed

---
-- (m1)    ret a >>= k  ===  k a
m1'  :: AltMonad m => (a -> m b) -> a -> m b 
m1' k a = 
     (ret a `bind` k)           --. T.def 'bind
 === ((joi . fmap k) (ret a))   --. T.reversed (T.def '(.))
 === (((joi . fmap k) . ret) a) --. T.reversed (T.prop 'composeAssoc)
 === ((joi . (fmap k . ret)) a) --. T.prop 'returnFREE
 === ((joi . (ret . k)) a)      --. T.prop 'composeAssoc
 === (((joi . ret) . k) a)      --. T.prop 'mjfr1
 === ((id . k) a)               --. T.def '(.)
 === (id (k a))                 --. T.def 'id
 === k a                        --. T.qed
---

-- (m2)    m >>= ret  ===  m 
m2'  :: AltMonad m => m a -> m a 
m2' m = 
     (m `bind` ret)        --. T.def 'bind
 === ((joi . fmap ret) m)  --. T.prop 'mjfr2
 === id m                  --. T.def 'id
 === m                     --. T.qed
---
-- (m3)    (m >>= v) >>= w  ===  m >>= (\x -> v x >>= w)
m3' :: AltMonad m => m a -> (a -> m b) -> (b -> m c) -> m c
m3' m v w =
     (m `bind` v) `bind` w                         --. T.def 'bind
 === (joi . fmap w) (m `bind` v)                   --. T.def 'bind
 === (joi . fmap w) ((joi . fmap v) m)             --. T.reversed (T.def '(.))
 === ((joi . fmap w) . joi . fmap v) m             --. T.reversed (T.prop 'composeAssoc)
 === (joi . fmap w . joi . fmap v) m               --. T.prop 'composeAssoc
 === (joi . (fmap w . joi) . fmap v) m             --. T.reversed (T.prop 'joinFREE)
 === (joi . (joi . fmap (fmap w)) . fmap v) m      --. T.reversed (T.prop 'composeAssoc)
 === (joi . joi . fmap (fmap w) . fmap v) m        --. T.prop 'composeAssoc
 === ((joi . joi) . fmap (fmap w) . fmap v) m      --. T.reversed (T.prop 'mjfr3Short)
 === ((joi . fmap joi) . fmap (fmap w) . fmap v) m --. T.reversed (T.prop 'composeAssoc)
 === (joi . fmap joi . fmap (fmap w) . fmap v) m   --. T.reversed (T.prop 'f2)
 === (joi . fmap joi . fmap (fmap w . v)) m        --. T.reversed (T.prop 'f2)
 === (joi . fmap (joi . fmap w . v)) m             --. T.reversed (T.def 'bind)
 === (m `bind` (joi . fmap w . v))                 --. T.reversed (T.eta)
 === (m `bind` (\x -> (joi . fmap w . v) x))       --. T.postulate
 === (m `bind` (\x -> ((joi . fmap w) . v) x))     --. T.def '(.)
 === (m `bind` (\x -> (joi . fmap w) (v x)))       --. T.reversed (T.def 'bind)
 === (m `bind` (\x -> v x `bind` w))               --. T.qed


----------------------------------------------------------------------------------------------
{-
Покажите, что рыбные законы класса типов Monad

ret >=> k        ===  k               -- (fish1)
k >=> ret        ===  k               -- (fish2)
(u >=> v) >=> w  ===  u >=> (v >=> w) -- (fish3)

следуют из законов 

joi . ret       ==  id         -- (mjfr1)
joi . fmap ret  ==  id         -- (mjfr2)
joi . fmap joi  ==  joi . joi  -- (mjfr3)

используя  реализацию (>=>) через fmap и joi.
-}

(>=>..) :: AltMonad m => (a -> m b) -> (b -> m c) -> a -> m c
g >=>.. h = joi . fmap h . g

---
-- (fish1)  ret >=> k  ===  k
fish1 :: AltMonad m => (a -> m b) -> a -> m b
fish1 k = 
     (ret >=>.. k)        --. T.def '(>=>..)
 === (joi . fmap k . ret) --. T.prop 'returnFREE
 === (joi . ret . k)      --. T.prop 'composeAssoc
 === ((joi . ret) . k)    --. T.prop 'mjfr1
 === (id . k)             --. T.prop 'composeLeftNeutral -- [Compose.composeLeftNeutral]
 === k                    --. T.qed
 --

-- (fish2)  k >=> ret  ===  k
fish2 :: AltMonad m => (a -> m b) -> a -> m b
fish2 k = 
     (k >=>.. ret)          --. T.def '(>=>..)
 === (joi . fmap ret . k)   --. T.prop 'composeAssoc
 === ((joi . fmap ret) . k) --. T.prop 'mjfr2
 === (id . k)               --. T.prop 'composeLeftNeutral -- [Compose.composeLeftNeutral]
 === k                      --. T.qed
--

-- (fish3)  (u >=> v) >=> w  ===  u >=> (v >=> w)
fish3 :: AltMonad m => (a -> m b) -> (b -> m c) -> (c -> m d) -> a -> m d
fish3 u v w =
     ((u >=>.. v) >=>.. w)                           --. T.def '(>=>..)
 === (joi . fmap w . (u >=>.. v))                    --. T.def '(>=>..)
 === (joi . fmap w . joi . fmap v . u)               --. T.prop 'composeAssoc
 === (joi . (fmap w . joi) . fmap v . u)             --. T.reversed (T.prop 'joinFREE)
 === (joi . (joi . fmap (fmap w)) . fmap v . u)      --. T.reversed (T.prop 'composeAssoc)
 === (joi . joi . fmap (fmap w) . fmap v . u)        --. T.prop 'composeAssoc
 === ((joi . joi) . fmap (fmap w) . fmap v . u)      --. T.reversed (T.prop 'mjfr3Short)
 === ((joi . fmap joi) . fmap (fmap w) . fmap v . u) --. T.reversed (T.prop 'composeAssoc)
 === (joi . fmap joi . fmap (fmap w) . fmap v . u)   --. T.prop 'composeAssoc
 === (joi . fmap joi . (fmap (fmap w) . fmap v) . u) --. T.reversed (T.prop 'f2)
 === (joi . fmap joi . fmap ((fmap w) . v) . u)      --. T.prop 'composeAssoc
 === (joi . (fmap joi . fmap ((fmap w) . v)) . u)    --. T.reversed (T.prop 'f2)
 === (joi . fmap (joi . fmap w . v) . u)             --. T.reversed (T.def '(>=>..))
 === (joi . fmap (v >=>.. w) . u)                    --. T.reversed (T.def '(>=>..))
 === (u >=>.. (v >=>.. w))                           --. T.qed
-- mjfr3  = 
--      (joi . fmap joi) === (joi . joi)       --. T.qed

--------------------------------------------------
infixr 1 >==>
class MonadFish m where 
  retu :: a -> m a
  (>==>) :: (a -> m b) -> (b -> m c) -> a -> m c
-- postulates (это не доказывается, а является частью рыбного определения монады)
fLN :: MonadFish m => (b -> m c) -> b -> m c
fLN k =
     (retu >==> k) --. T.postulate
 === k             --. T.qed

fLR :: MonadFish m => (a -> m c) -> a -> m c
fLR k =
     (k >==> retu) --. T.postulate
 === k             --. T.qed

fAss :: MonadFish m => (a -> m b) -> (b -> m c) -> (c -> m d) -> a -> m d
fAss u v w =
     ((u >==> v) >==> w) --. T.postulate
 === (u >==> (v >==> w)) --. T.qed


{-
Выразите (>>=), fmap, join  через  (>=>) и return.
-}

infixl 1 >>==
(>>==) :: MonadFish m => m a -> (a -> m b) -> m b
(>>==) m k = (id >==> k) m

fmap''' :: MonadFish m => (a -> b) -> m a -> m b
fmap''' f  = id >==> retu . f

join''' :: MonadFish m => m (m a) -> m a
join''' = id >==> id

{-
Покажите, что из рыбных законов 

retu >==> k       ===  k                   -- (fLN)
k >==> retu       ===  k                   -- (fRN)
(u >==> v) >=> w  ===  u >==> (v >==> w)   -- (fAss)

следуют законы класса типов Monad 

retu a >>== k        ===  k a                         -- (m1'')
m >>== retu          ===  m                           -- (m2'')
(m >>== k1) >>== k2  ===  m >>== (\x -> k1 x >>== k2) -- (m3'')

В преобразованиях понадобится "свободная теорема" для типа >=>

 (id >==> k2) . k1   ===   k1 >==> k2

-}

fishFREE :: MonadFish m => (a -> m b) -> (b -> m c) -> a -> m c
fishFREE k1 k2 = 
    ((id >==> k2) . k1)  --. T.postulate
 === (k1 >==> k2)        --. T.qed

-- fishFREE :: (forall a b c. (a -> m b) -> (b -> m c) -> a -> m c) 
--                -> (a -> m b) -> (b -> m c) -> a -> m c
-- fishFREE c k1 k2 a = 
--      c k1 k2 a      --. T.postulate
--  === c id k2 (k1 a) --. T.qed

-- return a >>== k   ===  k a
m1'' :: MonadFish m => a -> (a -> m b) -> m b
m1'' a k =
     (retu a >>== k)          --. T.def '(>>==)
 === ((id >==> k) (retu a))   --. T.reversed (T.def '(.))
 === (((id >==> k) . retu) a) --. T.prop 'fishFREE
 === ((retu >==> k) a)        --. T.prop 'fLN
 === k a                      --. T.qed

-- m >>== return  ===  m  
m2'' :: MonadFish m => m a -> m a
m2'' m =  
     (m >>== retu)      --. T.def '(>>==)
 === ((id >==> retu) m) --. T.prop 'fLR
 === id m               --. T.def 'id
 === m                  --. T.qed

-- (m >>== k1) >>== k2   ===   m >>== (\x -> k1 x >>== k2)
m3'' :: MonadFish m => m a -> (a -> m b) -> (b -> m c) -> m c
m3'' m k1 k2 = 
     ((m >>== k1) >>== k2)                --. T.def '(>>==)
 === ((id >==> k1) m >>== k2)             --. T.def '(>>==)
 === ((id >==> k2) ((id >==> k1) m))      --. T.reversed (T.def '(.))
 === (((id >==> k2) . (id >==> k1)) m)    --. T.prop 'fishFREE 
 === (((id >==> k1) >==> k2) m)           --. T.prop 'fAss
 === ((id >==> (k1 >==> k2)) m)           --. T.reversed (T.def '(>>==))
 === (m >>== (k1 >==> k2))                --. T.reversed (T.prop 'fishFREE)
 === (m >>== (id >==> k2) . k1)           --. T.def '(.)
 === (m >>== (\x -> (id >==> k2) (k1 x))) --. T.reversed (T.def '(>>==))
 === (m >>== (\x -> k1 x >>== k2))        --. T.qed






------------------------
--  Compose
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

