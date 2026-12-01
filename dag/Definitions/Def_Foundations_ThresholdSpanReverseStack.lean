import Definitions.Def_Foundations_ThresholdSpanEliminate

/-! Forward elimination records each original pivot equation. Reverse traversal
restores the solution in last-pivot-first order, including skipped zero rows
and inconsistent equations. -/
namespace Foundations.ThresholdSpanReverseStack
open ThresholdSpanEliminate
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
abbrev Frame (F : Type) (n : ℕ) := Row F n × Fin n
def restore (x : Fin n → F) (p : Frame F n) :=
  put x p.2 ((p.1.2-dot p.1.1 x)/p.1.1 p.2)

def forward : List (Row F n) → List (Frame F n) → Option (List (Frame F n))
  | [],saved => some saved
  | r::rs,saved => match pivot r with
    | none => if r.2=0 then forward rs saved else none
    | some j => forward (rs.map (reduce r j)) ((r,j)::saved)
termination_by rs _ => rs.length
decreasing_by all_goals simp

def backward (saved : List (Frame F n)) := saved.foldl restore (fun _ => 0)

theorem stack (rs : List (Row F n)) (saved : List (Frame F n)) :
    (forward rs saved).map backward=(solve rs).map (fun x => saved.foldl restore x) := by
  cases rs with
  | nil => simp [forward,solve,backward]
  | cons r rs =>
    cases pick : pivot r with
    | none =>
      rw [forward,solve,pick]
      by_cases zero : r.2=0 <;> simp [zero,stack rs saved]
    | some j =>
      rw [forward,solve,pick,stack (rs.map (reduce r j)) ((r,j)::saved)]
      simp only [Option.map_map,List.foldl_cons,Function.comp_def,restore]
termination_by rs.length
decreasing_by all_goals simp

theorem solver (rs : List (Row F n)) : (forward rs []).map backward=solve rs := by
  simpa using stack rs []

end Foundations.ThresholdSpanReverseStack
