import Definitions.Def_Foundations_Impl_GGM_RedEnc
import Theorems.Thm_Foundations_GGM_handler_exists
import Theorems.Thm_Foundations_GGM_pre_exists

open SigabaNeo Foundations

theorem solution (p : PRG.Params) (ell t1 : ℕ)
    (hn : p.outLen = 2 * p.seedLen) :
    ∃ c d : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∃ K : GGM.RedKit p ell t1 f, GGM.PolyKit p ell t1 f c d g K := by
  obtain ⟨c₁, d₁, hH⟩ := GGM.handler_exists p ell t1 hn
  obtain ⟨c₂, d₂, hP⟩ := GGM.pre_exists p t1
  exact GGM.redKit_of_specs p ell t1 hH hP
