import Definitions.Def_Foundations_Impl_GGM_RedEnc

open SigabaNeo Foundations

/-- Uniform form of `Foundations.GGM.redKit_exists`: polynomial kits of the GGM reduction with the
constant `c · size^D`, `c`, `D`, `d` chosen before the parameters,
`size = |paramsWord p| + ell + 2^t₁ + 1`. -/
theorem Foundations.GGM.redKit_exists_uniform :
    ∃ c D d : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ), p.outLen = 2 * p.seedLen →
      ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∃ K : GGM.RedKit p ell t1 f, GGM.PolyKit p ell t1 f (c * ((PRG.paramsWord p).length + ell + 2 ^ t1 + 1) ^ D) d g K := by
  sorry
