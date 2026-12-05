import Definitions.Def_Foundations_ThresholdSpanPivotSearch

/-! A tape writer selects a runtime operand packet from the first nonzero
coefficient of a packed row. Only the packet writers occur in the scan.
A subsequent arithmetic machine can consume the chosen packet once. -/
namespace Foundations.ThresholdSpanPivotWriter
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib GlueP
open Yao.PrepWriter ThresholdSpanEliminate
open PrimeShamirTapeSchemes (pack)
variable {q n : ℕ} [Fact q.Prime]
def scan (hit next : Writer) : ℕ → ℕ → Writer
  | 0,_ => next
  | k+1,off => test 1 off hit (scan hit next k (off+1))
def choose (w : ℕ) (hit : Fin n → Writer) (base : Writer) : List (Fin n) → Writer
  | [] => base
  | j::js => scan (hit j) (choose w hit base js) w (j.val*w)
theorem scanned (hit next : Writer) (e : Env) (xs tail : Word) (off : ℕ) (h : (e 1).drop off=xs++tail) :
    (scan hit next xs.length off).value e=if true∈xs then hit.value e else next.value e := by
  induction xs generalizing off with
  | nil => simp [scan]
  | cons x xs ih =>
    have rest : (e 1).drop (off+1)=xs++tail := by rw [←List.drop_drop,h];rfl
    have bit : hd ((e 1).drop off)=x := by rw [h];rfl
    cases x <;> simp [scan,test,bit,ih _ rest]
theorem choose_value (w : ℕ) (hw : q≤2^w) (r : Row (ZMod q) n) (e : Env)
    (input : e 1=pack w r.1) (hit : Fin n → Writer) (base : Writer) (js : List (Fin n)) :
    (choose w hit base js).value e=((js.find? (fun j => decide (r.1 j≠0))).elim base hit).value e := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    let rest := ((e 1).drop (j.val*w)).drop w
    have chunk : (e 1).drop (j.val*w)=toBits w (r.1 j).val++rest := by
      rw [←ThresholdGSFlatVector.slice w r.1 j,←input,List.take_append_drop]
    have hs := scanned (hit j) (choose w hit base js) e _ rest _ chunk
    simp only [length_toBits,ThresholdSpanPivotSearch.nonzero w hw,ih] at hs
    by_cases nz : r.1 j≠0 <;> simpa [choose,List.find?,nz] using hs
theorem scan_bound (w off len : ℕ) (hit next : Writer) (h : off+len≤w) :
    (scan hit next len off).bound≤next.bound+len*(w+hit.bound+5) := by
  induction len generalizing off with
  | zero => simp [scan]
  | succ len ih =>
    have hb := ih (off+1) (by omega)
    change off+5+hit.bound+(scan hit next len (off+1)).bound≤_
    rw [Nat.succ_mul];omega
theorem choose_bound (w B : ℕ) (hit : Fin n → Writer) (base : Writer) (hb : ∀ j,(hit j).bound≤B)
    (js : List (Fin n)) :
    (choose w hit base js).bound≤base.bound+js.length*w*(n*w+B+5) := by
  induction js with
  | nil => simp [choose]
  | cons j js ih =>
    have fit := Nat.mul_le_mul_right w j.isLt
    apply (scan_bound (n*w) (j.val*w) w (hit j) _ (by simpa [Nat.succ_mul] using fit)).trans
    calc _ ≤ (base.bound+js.length*w*(n*w+B+5))+w*(n*w+B+5) :=
            Nat.add_le_add ih (Nat.mul_le_mul_left _ (by have := hb j;omega))
         _ = _ := by simp [Nat.succ_mul];ring
end Foundations.ThresholdSpanPivotWriter
