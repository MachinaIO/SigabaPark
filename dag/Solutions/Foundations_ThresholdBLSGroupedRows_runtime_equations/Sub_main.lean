import Definitions.Def_Foundations_ThresholdBLSGroupedRows

open Foundations
open Foundations.ThresholdBLSGroupedRows
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib ThresholdBLSSelection ThresholdBLSGroupReply
variable {N : ℕ} (counts : Fin N → ℕ)

theorem solution (enc : Row counts → W) (b : Fin N → Bool) :
    (machine counts enc).run (List.ofFn b)=
      PMF.pure (encodeTuple (((order counts).filter (fun i => b i.1)).map enc)) := by
  apply Foundations.ThresholdBLSGroupedRows.run <;> assumption
