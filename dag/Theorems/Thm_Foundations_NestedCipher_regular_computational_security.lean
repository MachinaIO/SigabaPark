import Definitions.Def_Foundations_NestedCipherTransfer

open Foundations SigabaNeo NestedCipherTransfer

theorem Foundations.NestedCipher.regular_computational_security (p : Cipher.Params) (I : Impl Cipher.sig) (hs : Cipher.SemanticallySecure p I) (A : Machine)
    (μ : PMF Round) (U n L : ℕ) (h : Regular p I μ U n L) :
    (∀ b, game p I A μ b = μ.bind fun r => (uniformWord p.keyLen).bind fun k =>
      (CipherPredictions.layers p I (r.inner++k::r.outer) (msg r b)).bind
        (fun z => A.run (disclosure r++Turing.MultiTapeTM.frame z))) ∧
    |(game p I A μ false [true]).toReal-(game p I A μ true [true]).toReal| ≤ error p I U n L A := by
  sorry
