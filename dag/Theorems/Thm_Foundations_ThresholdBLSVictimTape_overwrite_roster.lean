import Definitions.Def_Foundations_ThresholdBLSVictimTape

open Foundations
open Foundations.ThresholdBLSVictimTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib NumberKit

theorem Foundations.ThresholdBLSVictimTape.overwrite_roster (w : ℕ) (x : W) (hx : x.length=w) (xs : List (Bool × W)) (hw : ∀ r∈xs,r.2.length=w) :
    (machine w xs.length).run (x++flags xs++words xs)=PMF.pure (overwrite x xs) := by
  sorry
