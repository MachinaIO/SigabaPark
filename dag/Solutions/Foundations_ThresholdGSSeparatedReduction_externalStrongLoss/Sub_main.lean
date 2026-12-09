import Definitions.Def_Foundations_ThresholdGSSeparatedReduction

open Foundations Foundations.ThresholdGSSeparatedReduction
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSSharedStrong ThresholdElGamalFull
open ThresholdGSProgrammedReconstruction Cslib.Crypto.Protocols.SecretSharing Probability
open scoped ENNReal
variable {G S : Type} [CommGroup G] {q N : ℕ} [Fact q.Prime]

theorem solution (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (code : G ↪ Word) (issue : Word → StateT S PMF Word) (I : Suite G q)
    (H : Word → Word) (K : Word → StateT S PMF Word) (g : G) (bit : Bool) (A : Adv q L G) (start : S)
    (ε : ℝ≥0∞) (bad : ∀ x s, (K x s).toOuterMeasure {r | r ≠ (H x,s)} ≤ ε)
    (D : ℕ) (pos : 1≤D) (ec : ∀ pk m d,(enc I g pk m d).IsQueryBounded D)
    (vc : ∀ ct d,(checkCT I ct d).IsQueryBounded D)
    (Q : ℕ) (ac : ∀ pk us cs,(A pk us cs).IsQueryBounded Q) :
    CloseTo (reduced p L code issue I K g bit A start) (strong p L code issue I H g bit A start) (Q*(D*ε)) := by
  exact Foundations.ThresholdGSSeparatedReduction.reducedLoss p L code issue I H K g bit A start ε bad D pos ec vc Q ac
