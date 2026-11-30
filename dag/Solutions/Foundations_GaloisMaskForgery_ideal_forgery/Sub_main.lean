import Definitions.Def_Foundations_GaloisMaskForgery

open SigabaNeo Foundations Foundations.GaloisLengths Foundations.GaloisMaskGame

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (block : Block ↪ F) (tag : (Length × Length) ↪ F) (card : Fintype.card F = 2^128)
    (B Q : ℕ) (ask : Log F → PMF Input) (submit : Log F → PMF (GaloisMaskForgery.Attempt F)) :
    prob (GaloisMaskForgery.game (digest block tag) B Q ask submit) (·=true) ≤ ((B+1 : ℕ) : ℝ)/2^128 := by
  exact GaloisMaskForgery.bound block tag card B Q ask submit
