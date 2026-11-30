import Definitions.Def_Foundations_NestedCipherWidth

open Foundations SigabaNeo NestedCipherTransfer

theorem Foundations.NestedCipher.fixed_width_security (p : Cipher.Params) (I : Impl Cipher.sig) (hs : Cipher.SemanticallySecure p I)
    (A : Machine) (μ : PMF Round) (U n L : ℕ) (legal : L∈p.msgLens)
    (step : ∀ (k m : Word), k.length=p.keyLen → m.length=L → ∀ c∈(Cipher.enc p I k m).support, c.length=L)
    (views : ∀ r∈μ.support, (disclosure r).length≤U ∧ r.outer.length≤n ∧
      (∀ k∈r.inner++r.outer, k.length=p.keyLen) ∧ r.left.length=L ∧ r.right.length=L) :
    |(game p I A μ false [true]).toReal-(game p I A μ true [true]).toReal| ≤ error p I U n L A := by
  sorry
