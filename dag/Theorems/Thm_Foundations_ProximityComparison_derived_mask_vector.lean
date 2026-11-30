import Definitions.Def_Foundations_ProximityMaskVector

open Foundations SigabaNeo Cslib Probability.PMF Foundations.PRFOutputBlocks Foundations.ProximityComparison

theorem Foundations.ProximityComparison.derived_mask_vector (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig)
    (P t : ℕ) [Fact P.Prime] (e : Fin t ↪ (Fin p.inLen → Bool))
    (hf : PRF.WellFormed p I) (hs : PRF.Secure p I)
    (hbits : 2^s*Reduction.factor s p t e ≤ 2^p.secBits)
    (hP : P*P ≤ 2^(params s p 1).outLen) (A : Machine) :
    let Q := params s p t
    let q := params s p 1
    let M := Vector.converter Q q P t
    let g := Generator.impl s p I t e
    let U := uniformOfFintype (Fin t → ZMod (P*P))
    |A.acceptProb ((PRG.realInstance Q g).bind M.run) - A.acceptProb (U.map (Vector.digits q P))| ≤
      Real.sqrt ((500000*(Vector.bound Q q P t : ℝ)*A.cost)/2^s) + t*Mask.error P q.outLen := by
  sorry
