import Definitions.Def_Foundations_CipherGuessBounds

open Foundations SigabaNeo Cslib.Probability.PMF CipherFixedQuery

theorem Foundations.CipherPredictions.recovery_security {M : Type} [Fintype M] [Nonempty M] (p : Cipher.Params) (im : Impl Cipher.sig)
    (hs : Cipher.SemanticallySecure p im) (enc : M → List Bool) (hi : Function.Injective enc)
    (L : ℕ) (hL : L ∈ p.msgLens) (hl : ∀ m, (enc m).length = L) (A : Machine) :
    let game := (uniformOfFintype M).bind fun m =>
      ((Cipher.cipherLaw p im (enc m)).bind A.run).map (fun w => decide (w=enc m))
    (game true).toReal - 1/(Fintype.card M : ℝ) ≤ wordError p im L L A := by
  sorry
