import Definitions.Def_Foundations_PRFOutputBlocksReduction

open Foundations SigabaNeo Foundations.PRFOutputBlocks

theorem Foundations.PRFOutputBlocks.secure_full (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig)
    (t : ℕ) (e : Fin t ↪ (Fin p.inLen → Bool)) (hf : PRF.WellFormed p I) :
    let g := Generator.impl s p I t e
    PRG.WellFormed (params s p t) g ∧ PRG.cost g ≤ Generator.costBound s p I t ∧
    (∀ A : Machine, let B := Reduction.red s p t e A
      B.cost ≤ Reduction.factor s p t e * A.cost ∧
      outputsOne (PRF.prfExp p (PRF.realFun p I) B) = A.acceptProb (PRG.realInstance (params s p t) g) ∧
      outputsOne (PRF.prfExp p (PRF.idealFun p) B) = A.acceptProb (PRG.idealInstance (params s p t))) ∧
    (PRF.Secure p I → 2^s*Reduction.factor s p t e ≤ 2^p.secBits → PRG.Secure (params s p t) g) := by
  sorry
