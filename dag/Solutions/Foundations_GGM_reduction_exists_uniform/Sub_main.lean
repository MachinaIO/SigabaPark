import Definitions.Def_Foundations_Impl_GGM_Uniform
import Theorems.Thm_Foundations_GGM_redKit_exists_uniform

open SigabaNeo Foundations

theorem solution :
    ∃ F D e : ℕ, ∀ (p : PRG.Params) (ell secBits' t1 : ℕ), p.outLen = 2 * p.seedLen →
      ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∀ A : Machine 1, ∃ B : Machine,
        GGM.ReductionLaw p ell secBits' t1 (Nat.log 2 A.time + 1) f A B ∧
          B.cost ≤ F * ((PRG.paramsWord p).length + ell + 2 ^ t1 + secBits' + 1) ^ D * (PRG.cost g * A.cost) ^ e :=
  GGMU.reduction_uniform_of GGM.redKit_exists_uniform
