import Definitions.Def_Foundations_ThresholdSpanWitness

/-! Instrumented row elimination. Pivot search charges at most n field tests.
Reducing a dense row charges one division and two field operations per
coefficient and target. Each successful back substitution includes a dot
product and a full vector update. These are field-operation charges. -/
namespace Foundations.ThresholdSpanWork
open ThresholdSpanEliminate
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}

def metered : List (Row F n) → ℕ × Option (Fin n → F)
  | [] => (0,some (fun _ => 0))
  | r::rs =>
    match pivot r with
    | none => if r.2=0 then
        let (z,v) := metered rs
        (n+1+z,v)
      else (n+1,none)
    | some j =>
      let (z,v) := metered (rs.map (reduce r j))
      let overhead := n+rs.length*(2*n+3)
      match v with
      | none => (overhead+z,none)
      | some x => (overhead+z+(3*n+2),some (put x j ((r.2-dot r.1 x)/r.1 j)))
termination_by rs => rs.length
decreasing_by all_goals simp

theorem bounded (rs : List (Row F n)) :
    (metered rs).2=solve rs ∧ (metered rs).1≤rs.length^2*(4*n+5) := by
  cases rs with
  | nil => simp [metered,solve]
  | cons r rs =>
    cases h : pivot r with
    | none =>
      obtain ⟨eq,le⟩ := bounded rs
      rw [metered,solve,h]
      by_cases hr : r.2=0 <;> simp [hr,eq] <;> nlinarith [Nat.zero_le (rs.length*n),Nat.zero_le (rs.length^2*n)]
    | some j =>
      let ts := rs.map (reduce r j)
      obtain ⟨eq,le⟩ := bounded ts
      have hl : ts.length=rs.length := by simp [ts]
      rw [metered,solve,h]
      rw [hl] at le
      dsimp [ts] at le eq
      generalize state : metered (rs.map (reduce r j))=res at *
      obtain ⟨z,v⟩ := res
      cases v <;> dsimp only at eq le ⊢ <;> rw [←eq] <;> simp [state] <;> nlinarith [Nat.zero_le (rs.length*n)]

termination_by rs.length
decreasing_by all_goals simp_all

end Foundations.ThresholdSpanWork
