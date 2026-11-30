import Definitions.Def_Foundations_Impl_GGM_Uniform
import Theorems.Thm_Foundations_GGM_handler_exists_uniform
import Theorems.Thm_Foundations_GGM_pre_exists_uniform

open SigabaNeo Foundations

theorem solution :
    ∃ c D d : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ), p.outLen = 2 * p.seedLen →
      ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∃ K : GGM.RedKit p ell t1 f, GGM.PolyKit p ell t1 f (c * ((PRG.paramsWord p).length + ell + 2 ^ t1 + 1) ^ D) d g K :=
  GGMU.redKit_uniform_of GGM.handler_exists_uniform GGM.pre_exists_uniform
