import Definitions.Def_Foundations_ThresholdGSSetupPrecision

open Foundations
open Foundations.ThresholdGSSetupPrecision
open SigabaNeo Cslib Probability Cslib.Probability.PMF Cslib.Crypto.Protocols.SecretSharing
open ThresholdGSInternalSetup ThresholdElGamalFull
open scoped ENNReal
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)
open Foundations.ThresholdGSSetupPrecision

theorem Foundations.ThresholdGSSetupPrecision.setup_error {β : Type} (w b t : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (g pk : (ZMod P)ˣ) (hg : g^q=1) (hL : L.card=p.threshold) (a : ZMod q)
    (cont : List Bool → PMF β) :
    CloseTo (((machine p L num w b t g).run (encodeTuple [ThresholdRSAUnitTape.word w pk])).bind cont)
      (((uniformOfFintype (Shamir.Randomness p)).map fun r =>
        initial p L num w b g pk (fun j => Shamir.share p r a j)).bind cont)
      (p.threshold*((q:ℝ≥0∞)/2^t)) := by
  sorry
