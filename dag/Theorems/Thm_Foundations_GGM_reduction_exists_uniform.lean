import Definitions.Def_Foundations_Impl_GGM_Secure

open SigabaNeo Foundations

/-- Uniform form of `Foundations.GGM.reduction_exists` (Boneh–Shoup Theorem 4.10's PRG adversary):
`F`, `D`, `e` chosen before all parameters (in particular before `λ'`), with the parameter
dependence `size^D`, `size = |paramsWord p| + ell + 2^t₁ + λ' + 1`. -/
theorem Foundations.GGM.reduction_exists_uniform :
    ∃ F D e : ℕ, ∀ (p : PRG.Params) (ell secBits' t1 : ℕ), p.outLen = 2 * p.seedLen →
      ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∀ A : Machine 1, ∃ B : Machine,
        GGM.ReductionLaw p ell secBits' t1 (Nat.log 2 A.time + 1) f A B ∧
          B.cost ≤ F * ((PRG.paramsWord p).length + ell + 2 ^ t1 + secBits' + 1) ^ D * (PRG.cost g * A.cost) ^ e := by
  sorry
