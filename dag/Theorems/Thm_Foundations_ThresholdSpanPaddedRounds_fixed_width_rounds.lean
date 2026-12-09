import Definitions.Def_Foundations_ThresholdSpanPaddedRounds

open Foundations Foundations.ThresholdSpanPaddedRounds
open ThresholdSpanEliminate ThresholdSpanReverseStack
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}

/-- Two fixed-count iterations over padded buffers agree with first-pivot elimination and reverse substitution, including inconsistent matrices. -/
theorem Foundations.ThresholdSpanPaddedRounds.fixed_width_rounds (rs hist : List (Row F n)) :
    let m := rs.length+hist.length
    let state := (rs++List.replicate hist.length zeroRow,hist++List.replicate rs.length zeroRow)
    let out := (forward^[rs.length]) state
    ((backward^[m]) (out.2,some (fun _ => 0))).2 =
      hist.foldl (fun x r => unwind r x) (solve rs) := by
  sorry
