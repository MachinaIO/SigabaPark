import Definitions.Def_Foundations_CounterTrials

open Foundations SigabaNeo

theorem solution (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (n : ℕ) (as : List CounterTrials.Attempt)
    (ht : n≤2^p.inLen) (hf : PRF.WellFormed p I) (hs : PRF.Secure p I)
    (inRange : ∀ a∈as,a.1<n)
    (bits : ∀ a, ∀ ha : a∈as, 2^s * TokenPrediction.factor s p a.1 ((inRange a ha).trans_le ht) ≤ 2^p.secBits) :
    (CounterTrials.success p I n as).toReal ≤ (as.map (CounterTrials.loss s p)).sum := by
  exact CounterTrials.many s p I n as ht hf hs inRange bits
