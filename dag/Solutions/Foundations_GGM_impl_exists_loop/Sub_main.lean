import Definitions.Def_Foundations_Impl_GGM_Secure

open SigabaNeo Foundations

theorem solution (p : PRG.Params) (ell secBits' : ℕ)
    (hn : p.outLen = 2 * p.seedLen) :
    ∃ C : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∃ impl : Impl PRF.sig, GGM.IsGGM p ell secBits' f impl ∧
        PRF.WellFormed (GGM.prfParams p ell secBits') impl ∧
        PRF.cost impl ≤ C * PRG.cost g ^ 6 := by
  refine ⟨GGM.ggmC p ell secBits', fun g f hf hfl => ?_⟩
  obtain ⟨h1, h2, h3⟩ := GGM.ggmImpl_spec p ell secBits' g f hn hf hfl
  exact ⟨GGM.ggmImpl p ell secBits' g, h1, h2, h3⟩
