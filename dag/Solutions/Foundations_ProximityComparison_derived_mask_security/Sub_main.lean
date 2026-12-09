import Definitions.Def_Foundations_ProximityDerivedMask

open Foundations SigabaNeo Cslib Probability.PMF Foundations.PRFOutputBlocks Foundations.ProximityComparison Foundations.ProximityComparison.Derived

theorem solution (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (P : ℕ) [Fact P.Prime]
    (x : Fin p.inLen → Bool) (hf : PRF.WellFormed p I) (hs : PRF.Secure p I)
    (hbits : 2^s*Single.factor s p ≤ 2^p.secBits) (hP : P*P ≤ 2^(params s p 1).outLen)
    (A : Machine) :
    let q := params s p 1
    (machine s p I P).cost ≤ bound s p I ∧
    |A.acceptProb ((uniformWord p.keyLen).bind fun k => (machine s p I P).run
        (RevocationTree.SenderPrep.arg (PRF.paramsWord p) k (PRF.funWord x))) -
      A.acceptProb ((uniformOfFintype (ZMod P × ZMod P)).map
        (fun z => ModuloChallenge.residue q ((Mask.pair P).symm z)))| ≤
      Real.sqrt ((500000*(ModuloChallenge.bound q : ℝ)*A.cost)/2^s) + Mask.error P q.outLen := by
  exact ⟨Derived.cost ..,Derived.security s p I P x hf hs hbits hP A⟩
