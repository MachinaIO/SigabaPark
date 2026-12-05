import Definitions.Def_Foundations_Impl_GGM_Uniform
import Theorems.Thm_Foundations_GGM_reduction_exists_uniform

open SigabaNeo Foundations

theorem solution :
    ∃ F D e : ℕ, ∀ (p : PRG.Params) (ell secBits' t1 : ℕ), p.outLen = 2 * p.seedLen →
      ell ≤ 2 ^ t1 →
      ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      PRG.WellFormed p g →
      ∃ impl : Impl PRF.sig,
        GGM.IsGGM p ell secBits' f impl ∧
        PRF.cost impl ≤ GGM.ggmC p ell secBits' * PRG.cost g ^ 6 ∧
        PRF.WellFormed (GGM.prfParams p ell secBits') impl ∧
        (PRG.Secure p g →
          2 ^ ((e + 2) * secBits' + 2 * t1 + 2) *
              (F * ((PRG.paramsWord p).length + ell + 2 ^ t1 + secBits' + 1) ^ D * PRG.cost g ^ e) ≤ 2 ^ p.secBits →
          PRF.Secure (GGM.prfParams p ell secBits') impl) :=
  GGMU.secure_uniform_of GGM.reduction_exists_uniform
