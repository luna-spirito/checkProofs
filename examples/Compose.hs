{-# LANGUAGE TemplateHaskellQuotes #-}
module Compose where

import ProofBase
import Tactic qualified as T

import Prelude hiding ((.), id, const, flip)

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