import Definitions.Def_Foundations_SealedTagWidePort

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM
open Foundations.SealedTagWidePort

theorem Foundations.SealedTagWidePort.relay_cost (v d L m : ℕ) (hl : L≤2^d) (A : Machine 1) :
    (machine v d L m hl A).cost≤overhead v d L m hl A*A.cost := by
  sorry
