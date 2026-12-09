import Definitions.Def_Foundations_ThresholdSpanReverseStack

/-! A pair of padded row buffers implements forward elimination and reverse
substitution by two fixed-count iterations. The history stores original augmented
rows, so each inverse step can recover its pivot directly from that row. -/
namespace Foundations.ThresholdSpanPaddedRounds
open ThresholdSpanEliminate ThresholdSpanReverseStack
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
abbrev R := Row F n
abbrev Buffers (F : Type) (n : ℕ) := List (Row F n) × List (Row F n)
def zeroRow : R (F:=F) (n:=n) := (fun _ => 0,0)
def eliminate (r s : R (F:=F) (n:=n)) := (pivot r).elim s (fun j => reduce r j s)
theorem eliminate_zero (r : R (F:=F) (n:=n)) : eliminate r zeroRow = zeroRow := by
  unfold eliminate
  cases pivot r <;> simp [zeroRow,reduce]
  funext i; simp
def forward (s : Buffers F n) : Buffers F n :=
  match s.1 with
  | [] => s
  | r::rs => (rs.map (eliminate r) ++ [zeroRow],(r::s.2).take s.2.length)
def unwind (r : R (F:=F) (n:=n)) (x : Option (Fin n → F)) :=
  match pivot r with
  | none => if r.2=0 then x else none
  | some j => x.map (fun y => restore y (r,j))
abbrev Ret (F : Type) (n : ℕ) := List (Row F n) × Option (Fin n → F)
def backward (s : Ret F n) : Ret F n :=
  match s.1 with
  | [] => s
  | r::rs => (rs++[zeroRow],unwind r s.2)

theorem backward_law (hist : List (Row F n)) (pad : ℕ) (x : Option (Fin n → F)) :
    ((backward^[hist.length]) (hist++List.replicate pad zeroRow,x)).2=hist.foldl (fun y r => unwind r y) x := by
  induction hist generalizing pad x with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons,Function.iterate_succ_apply,List.cons_append,backward,List.foldl_cons]
    rw [List.append_assoc,←List.replicate_succ',ih]

theorem rounds (rs hist : List (Row F n)) :
    let m := rs.length+hist.length
    let state := (rs++List.replicate hist.length zeroRow,hist++List.replicate rs.length zeroRow)
    let out := (forward^[rs.length]) state
    ((backward^[m]) (out.2,some (fun _ => 0))).2 =
      hist.foldl (fun x r => unwind r x) (solve rs) := by
  induction h : rs.length generalizing rs hist with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp h
    simpa [solve] using backward_law hist 0 (some (fun _ => 0))
  | succ k ih =>
    cases rs with
    | nil => simp at h
    | cons r rs =>
      have len : rs.length=k := by simpa using h
      let next := rs.map (eliminate r)
      have ln : next.length=k := by simp [next,len]
      have step : forward (r::(rs++List.replicate hist.length zeroRow),hist++List.replicate (k+1) zeroRow) =
          (next++List.replicate (r::hist).length zeroRow,(r::hist)++List.replicate next.length zeroRow) := by
        simp only [forward,List.map_append,List.map_replicate,eliminate_zero,List.length_append,List.length_replicate,List.length_cons,ln]
        apply Prod.ext
        · simp [next,List.append_assoc,List.replicate_succ']
        · change (r::(hist++List.replicate (k+1) zeroRow)).take (hist.length+(k+1)) = _
          rw [show hist.length+(k+1)=(hist.length+k)+1 by omega,List.take_succ_cons]
          simp [List.take_append]
      have recurse :=  ih next (r::hist) ln
      dsimp only at recurse ⊢
      rw [Function.iterate_succ_apply,List.cons_append,step]
      rw [show k+1+hist.length=next.length+(r::hist).length by simp only [ln,List.length_cons]; omega]
      rw [ln,List.length_cons] at *
      rw [recurse,List.foldl_cons]
      congr 1
      cases hp : pivot r with
      | none =>
        have e : eliminate r = id := by funext s; simp [eliminate,hp]
        simp [next,e,hp,unwind,solve]
      | some j =>
        have e : eliminate r = reduce r j := by funext s; simp [eliminate,hp]
        simp [next,e,hp,unwind,solve,restore]
end Foundations.ThresholdSpanPaddedRounds
