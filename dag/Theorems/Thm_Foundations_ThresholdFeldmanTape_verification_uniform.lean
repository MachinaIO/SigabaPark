import Definitions.Def_Foundations_ThresholdFeldmanTape

open Foundations SigabaNeo Foundations.ThresholdFeldmanTape

theorem Foundations.ThresholdFeldmanTape.verification_uniform (p q k w b : ℕ) [NeZero p] [Fact q.Prime] (x : ZMod q) :
    (verifier w b p k x).M.cost ≤ budget w b k ∧
    (1<p → 2*p≤2^w → q≤2^b → ∀ (g : (ZMod p)ˣ) (y : ZMod q) (C : Fin k → (ZMod p)ˣ),
      (verifier w b p k x).M.run (input w b g y C)=PMF.pure [decide (ThresholdElGamalFull.power g y =
        ThresholdFeldmanSharing.expected C x)]) ∧
    (1<p → 2*p≤2^w → q≤2^b → ∀ g : (ZMod p)ˣ, g^q=1 → Function.Injective (ThresholdElGamalFull.power (q := q) g) →
      ∀ (c : Fin k → ZMod q) (y : ZMod q), (verifier w b p k x).M.run
        (input w b g y (ThresholdFeldmanSharing.commit g c))=PMF.pure [decide (y=ThresholdFeldmanSharing.share c x)]) := by
  sorry
