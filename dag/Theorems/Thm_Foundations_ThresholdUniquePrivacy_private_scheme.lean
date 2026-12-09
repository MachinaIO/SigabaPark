import Definitions.Def_Foundations_ThresholdUniquePrivacy

open Foundations
open Foundations.ThresholdUniquePrivacy
open SigabaNeo Threshold ThresholdSigVariants
open Foundations.ThresholdUniquePrivacy

theorem Foundations.ThresholdUniquePrivacy.private_scheme (allow : ThresholdSig.Params → Prop) (f : Impl ThresholdSig.sig) (s : Impl Signature.sig)
    (correct : ∀ p, allow p → ThresholdSig.Correct p f ∧ Signature.Correct (params p) s)
    (keys : ∀ p, allow p → (ThresholdSig.keyGen p f).map Prod.fst=(Signature.keyGen (params p) s).map Prod.fst)
    (shared : ∀ p, allow p → ∀ pk m z, ThresholdSig.Accepts p f pk m z → accepts p s pk m z)
    (unique : ∀ p, allow p → ∀ pk m a b,ThresholdSig.IsMsg p m → accepts p s pk m a → accepts p s pk m b → a=b) :
    privateScheme allow f := by
  sorry
