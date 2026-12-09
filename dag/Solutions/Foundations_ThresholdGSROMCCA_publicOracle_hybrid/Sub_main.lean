import Definitions.Def_Foundations_ThresholdGSROMCCALaw

open Foundations Foundations.ThresholdGSROMCCA
open SigabaNeo Cslib Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull ROM
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem solution (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (hL : L.card=p.threshold) (I : Suite G q) (h : ROM.Params) (g : G)
    (order : ∀ v : G,v^q=1) (sim : G × G × G → Hash Word) (A : Adv q L G) (bit : Bool) :
    ((functionLaw h).bind fun H => strong I H g (reducer p L g sim A) bit) =
      (functionLaw h).bind fun H => hybrid I H g p L sim A bit := by
  exact Foundations.ThresholdGSROMCCA.random_hybrid p L hL I h g order sim A bit
