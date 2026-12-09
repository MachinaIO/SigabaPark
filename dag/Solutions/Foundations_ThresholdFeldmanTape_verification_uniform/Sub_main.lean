import Definitions.Def_Foundations_ThresholdFeldmanTape

open Foundations SigabaNeo Foundations.ThresholdFeldmanTape

theorem solution (p q k w b : ℕ) [NeZero p] [Fact q.Prime] (x : ZMod q) :
    (verifier w b p k x).M.cost ≤ budget w b k ∧
    (1<p → 2*p≤2^w → q≤2^b → ∀ (g : (ZMod p)ˣ) (y : ZMod q) (C : Fin k → (ZMod p)ˣ),
      (verifier w b p k x).M.run (input w b g y C)=PMF.pure [decide (ThresholdElGamalFull.power g y =
        ThresholdFeldmanSharing.expected C x)]) ∧
    (1<p → 2*p≤2^w → q≤2^b → ∀ g : (ZMod p)ˣ, g^q=1 → Function.Injective (ThresholdElGamalFull.power (q := q) g) →
      ∀ (c : Fin k → ZMod q) (y : ZMod q), (verifier w b p k x).M.run
        (input w b g y (ThresholdFeldmanSharing.commit g c))=PMF.pure [decide (y=ThresholdFeldmanSharing.share c x)]) := by
  refine ⟨cost ..,fun hp hw hb g y C => law hp hw hb g x y C,?_⟩
  intro hp hw hb g hg hi c y
  rw [law hp hw hb]
  simp only [ThresholdFeldmanSharing.accepts_iff g hg hi c x y]
