{-# LANGUAGE TemplateHaskellQuotes #-}
module CustomTactic where
import ProofBase hiding (Tactic)
import Tactic

-- | User tactic: prove the conversion by the trusted normalizer.
byNormalization :: Tactic
byNormalization l r = attempt (kernelBeta l r)

-- | Combinator: a tactic run right-to-left.
reversed :: Tactic -> Tactic
reversed t l r = do
  m <- t r l
  case m of
    Nothing -> return Nothing
    Just th -> return (Just (symThm th))

byNormalizationR :: Tactic
byNormalizationR = reversed byNormalization

-- | User tactic that always gives up.
never :: Tactic
never _ _ = return Nothing

betaChar :: Char
betaChar =
  (\x -> x) 'b'  --. L (Custom 'byNormalization)
 === 'b'         --. QED

revBetaChar :: Char
revBetaChar =
  'b'            --. L (Custom 'byNormalizationR)
 === (\x -> x) 'b'  --. QED

failChar :: Char
failChar =
  'a'      --. L (Custom 'never)
 === 'b'   --. QED
