import Definitions.Def_Foundations_ThresholdBLSSelectedSum

open Foundations
open Foundations.ThresholdBLSSelectedSum
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ModArith SubsetSumVerifyTape

theorem solution (w n q : ℕ) [NeZero q] (hw : 2*q≤2^w) (a : Fin n → ZMod q) (x : BitString n) :
    (ThresholdBLSSelectedSum.machine w n q).run (weights w a ++ List.ofFn x)=PMF.pure (toBits w (BitString.SubsetSum.hash a x).val) := by
  apply Foundations.ThresholdBLSSelectedSum.sum <;> assumption
