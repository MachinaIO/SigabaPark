import Definitions.Def_Foundations_Impl_GGM_RedKits

open SigabaNeo Foundations

theorem Foundations.GGM.redKit_exists (p : PRG.Params) (ell t1 : ℕ)
    (hn : p.outLen = 2 * p.seedLen) :
    ∃ c d : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∃ K : GGM.RedKit p ell t1 f, GGM.PolyKit p ell t1 f c d g K := by
  sorry
