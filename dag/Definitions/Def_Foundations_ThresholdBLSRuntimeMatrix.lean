import Definitions.Def_Foundations_ThresholdSpanAffineCost
import Definitions.Def_Foundations_ThresholdBLSRosterBudget

/-! Multiply a dense matrix supplied on the input tape by a vector supplied
on the same tape. Each bounded row call shares one dot-product program. -/
namespace Foundations.ThresholdBLSRuntimeMatrix
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashWires RSAHashStages ShamirRoot PrimeShamirTapeSchemes
open ThresholdSpanEliminate (dot)
variable {q R D : ℕ} [Fact q.Prime]
abbrev Word := List Bool
def raw (w : ℕ) (a : Fin R → Fin D → ZMod q) := (List.ofFn fun i => pack w (a i)).flatten
def rowSize (w D : ℕ) := w*D
def layout (w R D : ℕ) := [R*rowSize w D,rowSize w D]
def job (w D : ℕ) (j : Fin R) := tuple [.take (rowSize w D) (.drop (j.val*rowSize w D) (.reg 0)),
  .literal (List.replicate (rowSize w D) false),.reg 1]
noncomputable def prepare (w R D : ℕ) := route (layout w R D) (tuple (List.ofFn (job (R:=R) w D)))
def room (w R D : ℕ) := R*(2*(6*rowSize w D+3)+1)
noncomputable def machine (q w R D : ℕ) [Fact q.Prime] :=
  (prepare w R D).M.andThenLin (GenericThresholdSig.MapTape.applyAll (ThresholdSpanPackedAffine.dot q w D)
    (ThresholdSpanPackedAffine.joiner w R).M (room w R D) R)

theorem rawLen (w : ℕ) (a : Fin R → Fin D → ZMod q) : (raw w a).length=R*rowSize w D := by
  simp [raw,List.length_flatten,List.map_ofFn,Function.comp_def,pack_length,rowSize,List.ofFn_const]
theorem slice (w : ℕ) (a : Fin R → Fin D → ZMod q) (i : Fin R) :
    ((raw w a).drop (i.val*rowSize w D)).take (rowSize w D)=pack w (a i) := by
  induction R with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [show raw w a=pack w (a 0)++raw w (fun j => a j.succ) by simp [raw,List.ofFn_succ]]
    induction i using Fin.cases with
    | zero =>
      simp [rowSize,pack_length]
    | succ j =>
      have e : (pack w (a 0)).drop (j.val*rowSize w D+rowSize w D)=[] :=
        List.drop_eq_nil_iff.mpr (by simp [rowSize,pack_length])
      simp only [rowSize] at e
      simpa [Nat.succ_mul,List.drop_append,e,rowSize,pack_length] using ih (fun k => a k.succ) j

theorem zeros (w D : ℕ) : List.replicate (rowSize w D) false=pack w (fun _ : Fin D => (0 : ZMod q)) := by
  induction D with
  | zero => simp [rowSize,pack]
  | succ D ih =>
    simp only [pack,List.ofFn_succ,List.flatten_cons,ZMod.val_zero] at *
    rw [show rowSize w (D+1)=w+rowSize w D by unfold rowSize;ring,List.replicate_add,ih]
    simp [PolyUHF.toBits_zero]

theorem run (w : ℕ) (hw : 2*q≤2^w) (a : Fin R → Fin D → ZMod q) (x : Fin D → ZMod q) :
    (machine q w R D).run (encodeTuple [raw w a,pack w x])=PMF.pure (pack w (fun i => dot (a i) x)) := by
  let ys := fun i => encodeTuple [pack w (a i),pack w (fun _ : Fin D => (0:ZMod q)),pack w x]
  let xs := List.ofFn ys
  have prep := route_run (layout w R D) (tuple (List.ofFn (job (R:=R) w D))) [raw w a,pack w x]
    (by simp [layout,rawLen,pack_length,rowSize])
  simp [eval_tuple,List.map_ofFn,Function.comp_def,job,eval,slice,zeros (q:=q)] at prep
  have h : (prepare w R D).M.run (encodeTuple [raw w a,pack w x])=PMF.pure (encodeTuple xs) := prep
  have fits : (encodeTuple xs).length≤room w R D := by
    apply GenericThresholdDec.tuple_bound _ R (6*rowSize w D+3) (by simp [xs])
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    simp [ys,enc_len,bytes,pack_length,rowSize];omega
  have all : xs.map (ThresholdSpanPackedAffine.dot q w D).run=
      (List.ofFn (fun i => toBits w (dot (a i) x).val)).map PMF.pure := by
    simp [xs,ys,List.map_ofFn,Function.comp_def,ThresholdSpanPackedAffine.dot_run _ hw]
  have loop := GenericThresholdSig.MapTape.applyAll_run (ThresholdSpanPackedAffine.dot q w D)
    (ThresholdSpanPackedAffine.joiner w R).M xs _ fits
  rw [show xs.length=R from List.length_ofFn,all,GenericThresholdDec.seq_pure,PMF.pure_bind] at loop
  rw [machine,Machine.run_andThenLin,h,PMF.pure_bind]
  exact loop.trans (ThresholdSpanPackedAffine.join_run ..)

open MerkleBounds GQCost ThresholdBLSBudgetRules
local macro "polycost" : tactic => `(tactic|with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow)
theorem budget {ι : Type} {z : ι → ℕ} (q w r d : ι → ℕ) [∀ i,Fact (q i).Prime]
    (hw : Poly z w) (hr : Poly z r) (hd : Poly z d) : Poly z (fun i => (machine (q i) (w i) (r i) (d i)).cost) := by
  have hs : Poly z (fun i => rowSize (w i) (d i)) := hw.mul hd
  have pre : Poly z (fun i => (prepare (w i) (r i) (d i)).bound) := by
    apply rt
    · simp [layout,bytes];polycost
    · apply (hr.mul (((MerkleBounds.const 2).mul (((MerkleBounds.const 6).mul hs).add (MerkleBounds.const 3))).add (MerkleBounds.const 1))).of_le
      intro i
      apply ThresholdBLSRosterBudget.tupleBound
      intro j
      simp [job,layout,tuple,width]
      have h := Nat.min_le_left (rowSize (w i) (d i)) (r i*rowSize (w i) (d i)-j.val*rowSize (w i) (d i)); omega
  have joined : Poly z (fun i => (ThresholdSpanPackedAffine.joiner (w i) (r i)).bound) := by
    apply rt
    · simp [bytes];polycost
    · apply (hr.mul hw).of_le
      intro i
      apply (ThresholdSpanAffineCost.catBound _ _ _ (w i) ?_).trans_eq (by simp)
      intro e he
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
      simp [width,List.getElem?_replicate,j.isLt]
  have space : Poly z (fun i => room (w i) (r i) (d i)) := by unfold room;polycost
  exact GenericThresholdSig.KeyGenTape.seqCost (actual (s:=fun i => prepare (w i) (r i) (d i)) pre)
    (GenericThresholdSig.BlameTape.map_cost (ThresholdSpanAffineCost.dot hw hd)
      (actual (s:=fun i => ThresholdSpanPackedAffine.joiner (w i) (r i)) joined) space hr)
end Foundations.ThresholdBLSRuntimeMatrix
