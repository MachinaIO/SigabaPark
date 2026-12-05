import Definitions.Def_Foundations_Impl_CarterWegmanPoly

/-!
# Prediction with a single observed tag

Boneh–Shoup v0.6, Lemma 7.11 and Theorem 7.12, p. 276. The offset game uses the
book's product key: a Foundations hash key and an independent exactly uniform residue.
This includes non-power-of-two moduli without representing a uniform residue by a fixed
number of fair bits. The one-time authentication game uses the hash machine once to sign
and once to verify by equality. It tests freshness of the entire message/tag pair.
Randomness of an unbounded adversary is a distribution on deterministic strategies.
-/
namespace Foundations.HashPrediction
open SigabaNeo
abbrev Word := List Bool

theorem mix_le {α : Type} (μ : PMF α) (g : α → PMF Bool) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ a, prob (g a) (· = true) ≤ ε) : prob (μ.bind g) (· = true) ≤ ε := by
  simp only [CarterWegman.prob_true] at *
  have H : ∀ a, g a true ≤ ENNReal.ofReal ε := fun a =>
    (ENNReal.le_ofReal_iff_toReal_le ((g a).apply_ne_top true) hε).2 (h a)
  have H' : (μ.bind g) true ≤ ENNReal.ofReal ε := by
    rw [PMF.bind_apply]
    calc
      _ ≤ ∑' a, μ a * ENNReal.ofReal ε :=
        ENNReal.tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (H a) zero_le'
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact (ENNReal.le_ofReal_iff_toReal_le ((μ.bind g).apply_ne_top true) hε).1 H'

abbrev Msg (lens : Finset ℕ) := {m : Word // UHF.IsMsg lens m}

/-- A fixed strategy may abstain from signing and may forge on its queried message. -/
abbrev Strategy (p : UHF.BoundParams) :=
  Option (Msg p.msgLens) × (Word → Msg p.msgLens × Word)

noncomputable def forge (p : UHF.BoundParams) (I : Impl UHF.sig)
    (s : Strategy p) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k =>
    let H := UHF.hash I (UHF.boundParamsWord p) k
    match s.1 with
    | none => (H (s.2 []).1.val).map fun v => decide (v = (s.2 []).2)
    | some m => (H m.val).bind fun t =>
        (H (s.2 t).1.val).map fun v =>
          decide ((m.val, t) ≠ ((s.2 t).1.val, (s.2 t).2) ∧ v = (s.2 t).2)

/-- One masked hash evaluation per observed or checked tag, with the same offset. -/
noncomputable def masked (p : UHF.DUFParams) [NeZero p.modulus] (I : Impl UHF.sig)
    (m : Msg p.msgLens) (f : ZMod p.modulus → Msg p.msgLens × ZMod p.modulus) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k =>
    let H := UHF.hash I (UHF.dufParamsWord p) k
    (H m.val).bind fun u =>
      (Cslib.Probability.PMF.uniformOfFintype (ZMod p.modulus)).bind fun pad =>
        let t := UHF.digest p.modulus u + pad
        (H (f t).1.val).map fun v =>
          decide ((f t).1.val ≠ m.val ∧ UHF.digest p.modulus v + pad = (f t).2)

end Foundations.HashPrediction
