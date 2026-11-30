import Definitions.Def_Foundations_GaloisMaskGame

open SigabaNeo Foundations Foundations.GaloisLengths Foundations.GaloisMaskGame

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (block : Block ↪ F) (tag : (Length × Length) ↪ F) (card : Fintype.card F = 2^128)
    (B Q : ℕ) (ask : Log F → PMF Input) (submit : Log F → PMF (Submission F)) :
    prob (game (digest block tag) B Q ask submit) (· = true) ≤ ((B+1 : ℕ) : ℝ)/2^128 := by
  exact bound block tag card B Q ask submit
