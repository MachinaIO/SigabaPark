import Definitions.Def_Foundations_ThresholdSpanMatrixPass
import Definitions.Def_Foundations_Cascade_PacketRoute

/-! The pivot search reads each packed field coefficient on a bounded tape.
It returns the first nonzero column as a unary index, or the empty word
when the complete coefficient row is zero. -/
namespace Foundations.ThresholdSpanPivotSearch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib GlueP
open Yao.PrepWriter Cascade.PacketRoute ThresholdSpanEliminate
open PrimeShamirTapeSchemes (pack)
variable {n q : ℕ} [Fact q.Prime]

def index (j : Fin n) := List.replicate j.val true++[false]
def scan (hit : Word) (next : Writer) : ℕ → ℕ → Writer
  | 0,_ => next
  | k+1,off => test 1 off (lit hit) (scan hit next k (off+1))
def rows (w : ℕ) : List (Fin n) → Writer
  | [] => lit []
  | j::js => scan (index j) (rows w js) w (j.val*w)
noncomputable def machine (n w : ℕ) := route (2*(w*n)+1) [1] (rows w (List.finRange n))
def answer (z : Option (Fin n)) := (z.map index).getD []

theorem scanned (hit : Word) (next : Writer) (e : Env) (xs tail : Word) (off : ℕ) (h : (e 1).drop off=xs++tail) :
    (scan hit next xs.length off).value e=if true∈xs then hit else next.value e := by
  induction xs generalizing off with
  | nil => simp [scan]
  | cons x xs ih =>
    have rest : (e 1).drop (off+1)=xs++tail := by rw [←List.drop_drop,h];rfl
    have bit : SigabaNeo.Tape.hd ((e 1).drop off)=x := by rw [h];rfl
    cases x <;> simp [scan,test,lit,bit,ih _ rest]

theorem nonzero (w : ℕ) (hw : q≤2^w) (z : ZMod q) : true∈toBits w z.val ↔ z≠0 := by
  have zero (j : ℕ) : toBits j 0=List.replicate j false := by induction j <;> simp_all [toBits,List.replicate_succ]
  constructor
  · rintro mem rfl;simpa [zero] using mem
  · intro ne;by_contra no
    have eq : toBits w z.val=List.replicate (toBits w z.val).length false := List.eq_replicate_length.mpr (by
      intro v m;cases v <;> simp_all)
    rw [length_toBits,←zero] at eq
    have h := congrArg val eq
    rw [ModArith.toBits_lt_val (z.val_lt.trans_le hw),ModArith.toBits_lt_val (Nat.two_pow_pos w)] at h
    exact ne (ZMod.val_injective q (by simpa using h))

theorem run (w : ℕ) (hw : q≤2^w) (r : Row (ZMod q) n) :
    (machine n w).M.run (encodeTuple [pack w r.1])=PMF.pure (answer (pivot r)) := by
  let e := env (ld [1] [pack w r.1])
  have input : e 1=pack w r.1 := by simp [e,env,port,ld,updApp]
  have recur (js : List (Fin n)) : (rows w js).value e=answer (js.find? (fun j => decide (r.1 j≠0))) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      let rest := ((e 1).drop (j.val*w)).drop w
      have chunk : (e 1).drop (j.val*w)=toBits w (r.1 j).val++rest := by
        rw [←ThresholdGSFlatVector.slice w r.1 j,←input,List.take_append_drop]
      have hs := scanned (index j) (rows w js) e _ rest _ chunk
      simp only [length_toBits,nonzero w hw,ih] at hs
      by_cases nz : r.1 j≠0 <;> simpa [rows,List.find?,nz,answer] using hs
  rw [machine,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl (by simp [RSAHashStages.enc_len,RSAHashStages.bytes])]
  exact congrArg PMF.pure (recur (List.finRange n))

theorem scanned_cost (w off len : ℕ) (hit : Word) (next : Writer) (fit : off+len≤w) :
    (scan hit next len off).bound≤next.bound+len*(w+hit.length+6) := by
  induction len generalizing off with
  | zero => simp [scan]
  | succ len ih =>
    have h := ih (off+1) (by omega)
    change off+5+(hit.length+1)+(scan hit next len (off+1)).bound≤_
    rw [Nat.succ_mul];omega

theorem cost (n w : ℕ) : (machine n w).M.cost≤
    GGMHM.KM*((2*(w*n)+1)+1*(8*((2*(w*n)+1)+1)+2)+2*(1+n*w*(n*w+n+7))+2)^2 := by
  apply (machine n w).cost.trans
  have bound (js : List (Fin n)) : (rows w js).bound≤1+js.length*w*(n*w+n+7) := by
    induction js with
    | nil => simp [rows,lit]
    | cons j js ih =>
      have lim := Nat.mul_le_mul_right w j.isLt
      have one := scanned_cost (n*w) (j.val*w) w (index j) (rows w js) (by simpa [Nat.succ_mul] using lim)
      apply one.trans
      have h : (index j).length≤n+1 := by simp [index]
      calc _ ≤ (1+js.length*w*(n*w+n+7))+w*(n*w+n+7) := by exact Nat.add_le_add ih (Nat.mul_le_mul_left w (by omega))
           _ = _ := by simp [Nat.succ_mul];ring
  have b := bound (List.finRange n)
  simp only [List.length_finRange] at b
  change GGMHM.KM*(_+2*(rows w (List.finRange n)).bound+2)^2≤_
  gcongr <;> simp_all
end Foundations.ThresholdSpanPivotSearch
