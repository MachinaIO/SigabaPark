import Definitions.Def_Foundations_ThresholdGSValidation

open Foundations.ThresholdGSValidation Foundations.ThresholdElGamalFull Cslib.Crypto.Protocols.SecretSharing

theorem Foundations.ThresholdGSValidation.robust_combine {q N : ℕ} [Fact q.Prime] {G Msg Proof : Type} [CommGroup G]
    (p : Shamir.Params (ZMod q) (Fin N)) (verify : G → G → G → Proof → Bool) (ctOK : Bool)
    (g v : G) (hv : v^q=1) (a : ZMod q) (r : Shamir.Randomness p) (dec : G → Msg)
    (J : Finset (Fin N)) (hj : p.threshold<J.card) (w : J → Report G Proof) :
    let sk := Shamir.share p r a
    let out := Foundations.ThresholdGSValidation.combine p verify ctOK (fun i => power g (sk i)) v dec J w
    (∀ B, out = .inl B → ∀ i ∈ B, ctOK=true ∧ valid verify (power g (sk i)) v (w i)=false) ∧
    (certified verify g v sk J w → ∀ m, out = .inr m → m=regular ctOK dec v a) := by
  sorry
