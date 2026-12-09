import Definitions.Def_Foundations_FiatShamirROMVoteBits

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution {q : ℕ} [Fact q.Prime] {G : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] (g : G) (n cap : ℕ) (size : 2^n ≤ q)
    (yw : ElGamalStatementSigma.Cipher G ↪ ROM.Word) (tw : ((G × G) × (G × G)) ↪ ROM.Word)
    (zw : (FiatShamirROMVoteBits.Shares n × ZMod q × ZMod q) ↪ ROM.Word) (A : Machine 1) (input : ROM.Word) :
    (∀ w : ROM.Word, w.length=n → ∃ c, FiatShamirROMVoteBits.word n c = w) ∧
    (FiatShamirROMSound.execution ⟨cap,n⟩ A input).toOuterMeasure
      {r | FiatShamirROMBallot.forgery g (FiatShamirROMVoteBits.scalar n q size) yw tw
        (FiatShamirROMVoteBits.word n) zw ⟨cap,n⟩ r.1} ≤ (A.time+1 : ℕ) * ((1 : ℝ≥0∞)/2^n) := by
  exact ⟨FiatShamirROMVoteBits.covers n, FiatShamirROMBallot.bound g _ yw tw _ zw ⟨cap,n⟩ A input⟩
