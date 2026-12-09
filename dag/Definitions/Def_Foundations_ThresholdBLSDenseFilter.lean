import Definitions.Def_Foundations_ThresholdBLSRuntimeMatrix
import Definitions.Def_Foundations_ThresholdBLSRectangularKernel
import Definitions.Def_Foundations_ThresholdBLSOwnerMask

/-! Mask a cap-sized, runtime-supplied dense matrix and feed its exact packed
rows to the compiled rectangular solver. -/
namespace Foundations.ThresholdBLSDenseFilter
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing
open ShamirRoot RSAHashWires RSAHashStages PrimeShamirTapeSchemes
open ThresholdBLSGroupedKernel ThresholdBLSShapePacket ThresholdBLSRectangularKernel
open ThresholdBLSSelection ThresholdSpanTape
variable {q D R d n : ℕ} [Fact q.Prime]
abbrev Word := List Bool
def size (q D : ℕ) := CurveField.W q*(D+1)
def zeroRow : Equation q D := (0,0)
theorem wordZero (w : ℕ) : word w (zeroRow (q:=q) (D:=D))=List.replicate (w*(D+1)) false := by
  unfold word zeroRow
  simp only [ZMod.val_zero,PolyUHF.toBits_zero]
  change pack w (fun _ : Fin D => (0 : ZMod q))++_= _
  rw [←ThresholdBLSRuntimeMatrix.zeros (q:=q)]
  change List.replicate (w*D) false ++ List.replicate w false = _
  rw [Nat.mul_succ,List.replicate_add]

theorem chunks (w : ℕ) (z : Word) (a : Fin R → Word) (b : Fin R → Bool) (ha : ∀ i,(a i).length=w) :
    ThresholdBLSVictimPrefix.result w z (List.ofFn b) (List.ofFn a).flatten=
      (List.ofFn fun i => if b i then z else a i).flatten := by
  induction R with
  | zero => simp [ThresholdBLSVictimPrefix.result]
  | succ m ih =>
    simp only [List.ofFn_succ,List.flatten_cons,ThresholdBLSVictimPrefix.result]
    have len := ha 0
    rw [←len,List.take_left,List.drop_left,len]
    rw [ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ)]

def widths (q D R : ℕ) := [R,R*size q D]
noncomputable def args (q D R : ℕ) := route (widths q D R) (tuple [.reg 0,.literal (List.replicate (size q D) false),.reg 1])
noncomputable def clearRows (q D R : ℕ) := (args q D R).M.andThenLin (ThresholdBLSVictimPrefix.machine R (size q D))
noncomputable def machine (q D R : ℕ) [Fact q.Prime] :=
  ((clearRows q D R).andThenLin (routeN (R*size q D) [] (.framed .input)).M).andThenLin
    (ThresholdSpanCompleteSolver.machine q D R).M

theorem denseLen (a : Fin R → Equation q D) :
    (ThresholdBLSKernelLayout.dense (CurveField.W q) a).length=R*size q D := by
  simp [ThresholdBLSKernelLayout.dense,pack_length,size];ring

theorem clear (a : Fin R → Equation q D) (b : Fin R → Bool) : (clearRows q D R).run
    (encodeTuple [List.ofFn b,ThresholdBLSKernelLayout.dense (CurveField.W q) a])=
    PMF.pure (ThresholdBLSKernelLayout.dense (CurveField.W q) (fun i => if b i then zeroRow else a i)) := by
  let w := CurveField.W q
  let raw := ThresholdBLSKernelLayout.dense w a
  have len := denseLen a
  have routeLaw := route_run (widths q D R) (tuple [.reg 0,.literal (List.replicate (size q D) false),.reg 1])
    [List.ofFn b,raw] (by simp [widths,raw,w,denseLen])
  rw [clearRows,Machine.run_andThenLin,show (args q D R).M.run (encodeTuple [List.ofFn b,raw])=_
    from routeLaw,PMF.pure_bind]
  simp only [eval_tuple,List.map_cons,List.map_nil,eval,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rw [ThresholdBLSVictimPrefix.law _ _ _ _ _ (by simp) (by simp) len.le]
  apply congrArg PMF.pure
  simp only [List.map_id_fun,List.map_id]
  change ThresholdBLSVictimPrefix.result (size q D) (List.replicate (size q D) false) (List.ofFn b) raw=_
  rw [show raw=(List.ofFn fun i => word w (a i)).flatten by simp [raw,ThresholdBLSKernelLayout.matrix_word,List.map_ofFn,Function.comp_def],
    chunks _ _ _ _ (fun i => by simp [word,pack_length,w,size,Nat.mul_succ]),
    ThresholdBLSKernelLayout.matrix_word,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  cases h : b i <;> simp [h,Function.comp_def,wordZero,w,size]

theorem launch (a : Fin R → Equation q D) (b : Fin R → Bool) : (machine q D R).run
    (encodeTuple [List.ofFn b,ThresholdBLSKernelLayout.dense (CurveField.W q) a])=
    (ThresholdSpanCompleteSolver.machine q D R).M.run (encodeTuple [ThresholdBLSKernelLayout.dense (CurveField.W q)
      (fun i => if b i then zeroRow else a i)]) := by
  let rs := fun i => if b i then zeroRow else a i
  let raw := ThresholdBLSKernelLayout.dense (CurveField.W q) rs
  have f : (routeN (R*size q D) [] (.framed .input)).M.run raw=PMF.pure (encodeTuple [raw]) := by
    rw [routeN,routing _ _ _ _ (denseLen rs)]
    simp [raw,eval,frame_id,encodeTuple_cons,encodeTuple_nil]
  rw [machine,Machine.run_andThenLin,Machine.run_andThenLin,clear,PMF.pure_bind,f,PMF.pure_bind]


theorem solve (a : Fin R → Equation q D) (b : Fin R → Bool) : ((machine q D R).run
    (encodeTuple [List.ofFn b,ThresholdBLSKernelLayout.dense (CurveField.W q) a])).map (ThresholdSpanCompleteSolver.decode q D)=
    PMF.pure (ThresholdSpanEliminate.solve (List.ofFn fun i => if b i then zeroRow else a i)) := by
  rw [launch]
  exact ThresholdSpanCompleteSolver.run (fun i => if b i then zeroRow else a i)

theorem budget {ι : Type} {z : ι → ℕ} (q D R : ι → ℕ) [∀ i,Fact (q i).Prime]
    (hq : MerkleBounds.Poly z (fun i => (q i).size)) (hd : MerkleBounds.Poly z D) (hr : MerkleBounds.Poly z R) :
    MerkleBounds.Poly z (fun i => (machine (q i) (D i) (R i)).cost) := by
  have hs : MerkleBounds.Poly z (fun i => size (q i) (D i)) :=
    (hq.add (MerkleBounds.const 1)).mul (hd.add (MerkleBounds.const 1))
  have ha : MerkleBounds.Poly z (fun i => (args (q i) (D i) (R i)).bound) := by
    apply GQCost.rt <;> simp [widths,tuple,width,bytes]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul
  have cl := GenericThresholdSig.KeyGenTape.seqCost (ThresholdBLSBudgetRules.actual (s:=fun i => args (q i) (D i) (R i)) ha)
    (ThresholdBLSBudgetRules.actual (s:=fun i => ThresholdBLSRosterInstall.update (R i) (size (q i) (D i)))
      (ThresholdBLSRosterBudget.update R _ hr hs))
  have hf := hr.mul hs
  obtain ⟨c,e,solver⟩ := ThresholdSpanSharedSolver.cost_poly
  exact GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdSig.KeyGenTape.seqCost cl
    (ThresholdBLSBudgetRules.actual (s:=fun i => routeN (R i*size (q i) (D i)) [] (.framed .input))
      (GQCost.wire hf (((MerkleBounds.const 2).mul hf).add (MerkleBounds.const 1)))))
    (((MerkleBounds.const c).mul ((((hr.add hd).add hq).add (MerkleBounds.const 1)).pow e)).of_le (fun i => solver (q i) (D i) (R i)))
end Foundations.ThresholdBLSDenseFilter
