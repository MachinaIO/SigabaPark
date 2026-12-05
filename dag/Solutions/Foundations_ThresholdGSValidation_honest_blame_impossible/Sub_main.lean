import Definitions.Def_Foundations_ThresholdGSValidation

open Foundations.ThresholdGSValidation Foundations.ThresholdElGamalFull Cslib.Crypto.Protocols.SecretSharing

theorem solution {q N : ℕ} [Fact q.Prime] {G Msg Proof : Type} [CommGroup G] (p : Shamir.Params (ZMod q) (Fin N))
    (g : G) (honestProof : G → G → G → Proof → Prop) (verify : G → G → G → Proof → Bool)
    (complete : ∀ u v z π, dh (q := q) g u v z → honestProof u v z π → verify u v z π=true)
    (ctOK : Bool) (sk : Fin N → ZMod q) (v : G) (dec : G → Msg) (J : Finset (Fin N))
    (w : J → Report G Proof) (B : Finset J) (i : J) (π : Proof)
    (hw : w i=some (power v (sk i),π)) (hh : honestProof (power g (sk i)) v (power v (sk i)) π)
    (hb : Foundations.ThresholdGSValidation.combine p verify ctOK (fun j => power g (sk j)) v dec J w = .inl B) :
    i ∉ B := by
  exact honest_unblamed p g honestProof verify complete ctOK sk v dec J w B i π hw hh hb
