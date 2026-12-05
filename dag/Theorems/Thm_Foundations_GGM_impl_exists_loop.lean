import Definitions.Def_Foundations_Impl_GGM_Secure

open SigabaNeo Foundations

theorem Foundations.GGM.impl_exists_loop (p : PRG.Params) (ell secBits' : ℕ)
    (hn : p.outLen = 2 * p.seedLen) :
    ∃ C : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∃ impl : Impl PRF.sig, GGM.IsGGM p ell secBits' f impl ∧
        PRF.WellFormed (GGM.prfParams p ell secBits') impl ∧
        PRF.cost impl ≤ C * PRG.cost g ^ 6 := by
  sorry
