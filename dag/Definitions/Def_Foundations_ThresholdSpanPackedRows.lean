import Definitions.Def_Foundations_ThresholdSpanRestoreTape

/-! Fixed-width augmented matrix representation. Routing separates the first
equation from the remaining equations and passes them through native pivot
elimination, including the right-hand side column. -/
namespace Foundations.ThresholdSpanPackedRows
open SigabaNeo Cslib SigabaNeo.Lattices.Algo CurveField RSAHashWires RSAHashStages ShamirRoot
open PrimeShamirTapeSchemes (pack)
open ThresholdSpanEliminate
open ThresholdSpanMatrixPass (slot point)
open ThresholdSpanPackedAffine (catAll cat_eval)
variable {q m n : ℕ} [Fact q.Prime]
def aug (r : Row (ZMod q) n) : Fin (n+1) → ZMod q := Fin.lastCases r.2 r.1
abbrev cells (m n : ℕ) := m*(n+1)
def entries (rs : Fin m → Row (ZMod q) n) (z : Fin (cells m n)) := aug (rs (point z).1) (point z).2
def data (rs : Fin m → Row (ZMod q) n) := pack (W q) (entries rs)
def dims (q m n : ℕ) := [(W q)*cells m n]
def get (q reg : ℕ) (i : Fin m) (j : Fin (n+1)) := ThresholdSpanMatrixPass.get (W q) reg (slot i j)
def headRow (q m n reg : ℕ) := catAll (List.ofFn fun j : Fin (n+1) => get q reg (0 : Fin (m+1)) j)
def headCoeff (q m n reg : ℕ) := catAll (List.ofFn fun j : Fin n => get q reg (0 : Fin (m+1)) j.castSucc)
def headRhs (q m n reg : ℕ) := get q reg (0 : Fin (m+1)) (Fin.last n)
def tailRows (q m n reg : ℕ) := catAll (List.ofFn fun z : Fin (cells m n) => get q reg (point z).1.succ (point z).2)

theorem lookup (rs : Fin m → Row (ZMod q) n) (fs : List (List Bool)) (reg : ℕ)
    (h : fs[reg]?.getD []=data rs) (i : Fin m) (j : Fin (n+1)) :
    eval id (encodeTuple fs) fs (get q reg i j)=word q (aug (rs i) j).val := by
  simp only [get,ThresholdSpanMatrixPass.get,eval,h,data,ThresholdGSFlatVector.slice,entries,point,slot,Equiv.symm_apply_apply]
  rfl
theorem extracted (rs : Fin (m+1) → Row (ZMod q) n) (fs : List (List Bool)) (reg : ℕ) (h : fs[reg]?.getD []=data rs) :
    eval id (encodeTuple fs) fs (headRow q m n reg)=pack (W q) (aug (rs 0)) ∧
    eval id (encodeTuple fs) fs (headCoeff q m n reg)=pack (W q) (rs 0).1 ∧
    eval id (encodeTuple fs) fs (headRhs q m n reg)=word q (rs 0).2.val ∧
    eval id (encodeTuple fs) fs (tailRows q m n reg)=data (fun i => rs i.succ) := by
  simp only [headRow,headCoeff,headRhs,tailRows,cat_eval,List.map_ofFn,Function.comp_def,lookup rs fs reg h]
  simp only [aug,Fin.lastCases_castSucc,Fin.lastCases_last]
  repeat' constructor

noncomputable def split (q m n : ℕ) := route (dims q (m+1) n) (tuple [headRow q m n 0,tailRows q m n 0])
noncomputable def skip (q m n : ℕ) := route (dims q (m+1) n) (tuple [tailRows q m n 0])
theorem skip_run (rs : Fin (m+1) → Row (ZMod q) n) :
    (skip q m n).M.run (encodeTuple [data rs])=PMF.pure (encodeTuple [data (fun i => rs i.succ)]) := by
  rw [skip,route_run _ _ _ (by simp [dims,data]),eval_tuple]
  simp only [List.map_cons,List.map_nil,(extracted rs [data rs] 0 rfl).2.2.2]
def packAll (m : ℕ) := tuple [catAll (List.ofFn (fun z : Fin m => .reg z.val))]
noncomputable def pass (q m : ℕ) (j : Fin n) :=
  seq (split q m n) (seq (SigmaParallel.stage (ThresholdSpanMatrixPass.machine q m j.castSucc))
    (route (List.replicate (cells m n) (W q)) (packAll (cells m n))))
theorem pass_run (rs : Fin (m+1) → Row (ZMod q) n) (j : Fin n) (hn : (rs 0).1 j≠0) :
    (pass q m j).M.run (encodeTuple [data rs])=
      PMF.pure (encodeTuple [data (fun i => reduce (rs 0) j (rs i.succ))]) := by
  let rows := fun i : Fin m => rs i.succ
  let p := aug (rs 0)
  let mat := fun i => aug (rows i)
  let reduced := fun i => reduce (rs 0) j (rows i)
  have sp := route_run (dims q (m+1) n) (tuple [headRow q m n 0,tailRows q m n 0]) [data rs] (by simp [dims,data])
  have ext := extracted rs [data rs] 0 rfl
  simp only [eval_tuple,List.map_cons,List.map_nil,ext.1,ext.2.2.2] at sp
  have nz : p j.castSucc≠0 := by simpa [p,aug] using hn
  have run := ThresholdSpanMatrixPass.run p mat j.castSucc nz
  have each (z : Fin (cells m n)) : ThresholdSpanMatrixPass.update p mat j.castSucc z=entries reduced z := by
    unfold ThresholdSpanMatrixPass.update entries
    induction (point z).2 using Fin.lastCases with
    | last => simp [p,mat,aug,reduced,reduce]
    | cast i => simp [p,mat,aug,reduced,reduce]
  simp_rw [each] at run
  let out := List.ofFn (fun z => word q (entries reduced z).val)
  have rt := route_run (List.replicate (cells m n) (W q)) (packAll (cells m n)) out (by simp [out,List.map_ofFn,List.ofFn_const,Function.comp_def,word,AdditivePad.word])
  change (split q m n).M.run _=PMF.pure (encodeTuple [pack (W q) p,ThresholdSpanMatrixPass.packed (W q) mat]) at sp
  rw [pass,followed _ _ _ _ sp,followed _ _ _ _ run,rt]
  simp [packAll,eval_tuple,cat_eval,List.map_ofFn,Function.comp_def,out,eval,data,pack,reduced,rows]
  rfl
end Foundations.ThresholdSpanPackedRows
