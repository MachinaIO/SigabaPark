import Definitions.Def_Foundations_TokenPrediction

open Foundations SigabaNeo

theorem solution (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (q : ℕ) (ht : q+1≤2^p.inLen)
    (hf : PRF.WellFormed p I) (hs : PRF.Secure p I) (hbits : 2^s*TokenPrediction.factor s p q ht ≤ 2^p.secBits)
    (A : Machine) :
    let g := PRFOutputBlocks.params s p (q+1)
    let z := q*p.outLen
    let c := TokenPrediction.bound (Turing.MultiTapeTM.frame (PRG.paramsWord g)).length z p.outLen A.cost
    (TokenPrediction.predict A z (TokenPrediction.stream s p I q ht) [true]).toReal ≤ 1/(2:ℝ)^p.outLen + Real.sqrt (c/(2:ℝ)^s) := by
  exact TokenPrediction.fresh s p I q ht hf hs hbits A
