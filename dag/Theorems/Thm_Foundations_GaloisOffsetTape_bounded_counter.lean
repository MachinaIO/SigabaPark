import Definitions.Def_Foundations_GaloisOffsetTape

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GaloisBlockQueries GaloisCounter GaloisPrefixBound
open GaloisLaneCoupling GaloisVariableCounter GlueP ElGamalM GGMHM
open Foundations.GaloisOffsetTape

theorem Foundations.GaloisOffsetTape.bounded_counter (j : ℕ) (x : Bits) :
    (machine j).run (PRF.funWord x)=PMF.pure (PRF.funWord (offset x j)) := by
  sorry
