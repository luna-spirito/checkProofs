{-# LANGUAGE TemplateHaskellQuotes #-}
module CustomTactic where
import ProofBase
import Tactic
import Tactic qualified as T

-- | User tactic: prove the conversion by the trusted normalizer.
byNormalization :: Tactic
byNormalization l r = attempt (kernelBeta l r)

byNormalizationR :: Tactic
byNormalizationR = T.reversed byNormalization

-- | User tactic that always gives up.
never :: Tactic
never _ _ = return Nothing

betaChar :: Char
betaChar =
  (\x -> x) 'b'  --. byNormalization
 === 'b'         --. T.qed

revBetaChar :: Char
revBetaChar =
  'b'            --. byNormalizationR
 === (\x -> x) 'b'  --. T.qed

failChar :: Char
failChar =
  'a'      --. never
 === 'b'   --. T.qed
