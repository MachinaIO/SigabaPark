import Definitions.Def_Foundations_Impl_GGM_Extract
import Theorems.Thm_Foundations_GGM_redKit_exists

open SigabaNeo Foundations

theorem solution (p : PRG.Params) (ell secBits' t1 : ℕ)
    (hn : p.outLen = 2 * p.seedLen) :
    ∃ F e : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∀ A : Machine 1, ∃ B : Machine,
        GGM.ReductionLaw p ell secBits' t1 (Nat.log 2 A.time + 1) f A B ∧
          B.cost ≤ F * (PRG.cost g * A.cost) ^ e :=
  GGM.reduction_of_kits p ell secBits' t1 hn GGMExt.extKit
    (GGM.redKit_exists p ell t1 hn)
