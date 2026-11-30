import Definitions.Def_Foundations_PrimeShamir

open Foundations.PrimeShamir

theorem solution {q : ℕ} [Fact q.Prime] (J : Finset (ZMod q)) (y : ZMod q) :
    ∃ w : ZMod q → ZMod q, ∀ f : Polynomial (ZMod q), f.degree < J.card →
      f.eval y = ∑ j ∈ J, w j*f.eval j ∧
      ∀ (G : Type) [CommGroup G] (g : G), g^q=1 →
        ∏ j ∈ J, (g^(f.eval j).val)^(w j).val = g^(f.eval y).val := by
  exact ⟨weight J y,fun f hf => ⟨interpolation J y f hf,fun _ _ g hg => in_exponent g hg J y f hf⟩⟩
