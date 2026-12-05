import Definitions.Def_Foundations_ThresholdBLSDimensionTape

open Foundations Foundations.ThresholdBLSDimensionTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit ElGamalM
open ThresholdBLSSource

theorem solution (N D B L : ℕ) (entry : ℕ → ℕ → W) (h : ∀ n≤N,∀ d≤D,(entry n d).length≤L)
    (c : Choice) (hn : c.n≤N) (hd : c.d≤D) (hb : c.word.length≤B) :
    (machine N D B entry).run c.word=PMF.pure (entry c.n c.d) := by
  apply Foundations.ThresholdBLSDimensionTape.run_choice <;> assumption
