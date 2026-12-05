import Definitions.Def_Foundations_ThresholdGSROMTransfer

open Foundations Foundations.ThresholdGSROMCCA
open SigabaNeo Cslib Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull ROM
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem solution (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (hL : L.card=p.threshold) (I : Suite G q) (h : ROM.Params) (g : G)
    (order : ∀ v : G,v^q=1) (sim : G × G × G → Hash Word) (A : Adv q L G) :
    let B := proofClient p L I g A
    let S := reducer p L g sim A
    ∃ b : Bool, |proofRate h I.prove (B true) - proofRate h I.prove (B false)| ≤
      |strongRate I h g S true - strongRate I h g S false| +
        2*|proofRate h I.prove (B b) - proofRate h (fun _ => sim) (B b)| := by
  exact Foundations.ThresholdGSROMCCA.transfer p L hL I h g order sim A
