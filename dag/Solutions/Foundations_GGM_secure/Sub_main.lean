import Definitions.Def_Foundations_Impl_GGM_Secure
import Theorems.Thm_Foundations_GGM_reduction_exists

open SigabaNeo Foundations

theorem solution (p : PRG.Params) (ell secBits' t1 : ℕ)
    (hn : p.outLen = 2 * p.seedLen) (hell : ell ≤ 2 ^ t1) :
    ∃ C F e : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      PRG.WellFormed p g →
      ∃ impl : Impl PRF.sig,
        GGM.IsGGM p ell secBits' f impl ∧
        PRF.cost impl ≤ C * PRG.cost g ^ 6 ∧
        PRF.WellFormed (GGM.prfParams p ell secBits') impl ∧
        (PRG.Secure p g →
          2 ^ ((e + 2) * secBits' + 2 * t1 + 2) * (F * PRG.cost g ^ e) ≤ 2 ^ p.secBits →
          PRF.Secure (GGM.prfParams p ell secBits') impl) :=
  GGM.secure_of_reduction_exists p ell secBits' t1 hn hell (GGM.reduction_exists p ell secBits' t1 hn)
