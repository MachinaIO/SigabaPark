import Definitions.Def_Foundations_ThresholdGSProgrammableSetup

open Foundations Foundations.ThresholdGSProgrammableSetup
open SigabaNeo Cslib ROM Probability Cslib.Probability.PMF Cslib.Crypto.Protocols.SecretSharing
open Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter ThresholdGSInternalSetup
open scoped ENNReal
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)

theorem solution {α : Type} (w b t : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (g pk : (ZMod P)ˣ)
    (hg : g^q=1) (hL : L.card=p.threshold) (a : ZMod q) (K : ROM.Word → PMF α) :
    CloseTo (((ThresholdGSProgrammableSetup.machine p L num w b t g).run (encodeTuple [ThresholdRSAUnitTape.word w pk])).bind K)
      ((uniformOfFintype (Shamir.Randomness p)).bind (fun r => K (start (initial p L num w b g pk (fun j => Shamir.share p r a j)))))
      (p.threshold*((q:ℝ≥0∞)/2^t)) := by
  exact Foundations.ThresholdGSProgrammableSetup.adaptive p L num w b t hw hn hb g pk hg hL a K
