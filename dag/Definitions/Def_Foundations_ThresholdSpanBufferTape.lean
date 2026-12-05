import Definitions.Def_Foundations_ThresholdSpanDynamicRestore
/-! Physical fixed-width forward and reverse buffer transitions. Each pass
returns exactly the same field layout that it received. -/
namespace Foundations.ThresholdSpanBufferTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib CurveField ShamirRoot RSAHashStages RSAHashWires
open ThresholdSpanEliminate ThresholdSpanPackedRows
open ThresholdSpanMatrixPass (point)
open ThresholdSpanPaddedRounds (zeroRow eliminate)
open ThresholdSpanPackedAffine (catAll cat_eval)
open PrimeShamirTapeSchemes (pack)
variable {q m n : ℕ} [Fact q.Prime]
abbrev Rows (q m n : ℕ) := Fin (m+1) → Row (ZMod q) n
def shift (a : Rows q m n) : Rows q m n := Fin.lastCases zeroRow (fun i => a i.succ)
def push (r : Row (ZMod q) n) (h : Rows q m n) : Rows q m n := Fin.cons r (fun i => h i.castSucc)
def collect (m n : ℕ) (f : Fin m → Fin (n+1) → Expr) :=
  catAll (List.ofFn fun z : Fin (cells m n) => f (point z).1 (point z).2)
def shifted (q m n reg : ℕ) := collect (m+1) n (fun i j => Fin.lastCases (.literal (word q 0)) (fun l => get q reg l.succ j) i)
def pushed (q m n src reg : ℕ) := collect (m+1) n (fun i j => Fin.cases (get q src (0 : Fin (m+1)) j) (fun l => get q reg l.castSucc j) i)
theorem collected (fs : List (List Bool)) (rs : Fin m → Row (ZMod q) n) (f : Fin m → Fin (n+1) → Expr)
    (h : ∀ i j,eval id (encodeTuple fs) fs (f i j)=word q (aug (rs i) j).val) :
    eval id (encodeTuple fs) fs (collect m n f)=data rs := by
  simp only [collect,cat_eval,List.map_ofFn,Function.comp_def,h]
  rfl
theorem shift_eval (rs : Rows q m n) (fs : List (List Bool)) (reg : ℕ) (hr : fs[reg]?.getD []=data rs) :
    eval id (encodeTuple fs) fs (shifted q m n reg)=data (shift rs) := by
  apply collected
  intro i j
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases <;> simp [shift,zeroRow,aug,eval]
  | cast l => simpa [shift] using lookup rs fs reg hr l.succ j
theorem push_eval (rs hist : Rows q m n) (fs : List (List Bool)) (src reg : ℕ)
    (hr : fs[src]?.getD []=data rs) (hh : fs[reg]?.getD []=data hist) :
    eval id (encodeTuple fs) fs (pushed q m n src reg)=data (push (rs 0) hist) := by
  apply collected
  intro i j
  cases i using Fin.cases with
  | zero => simpa [push] using lookup rs fs src hr 0 j
  | succ l => simpa [push] using lookup hist fs reg hh l.castSucc j
def rowBytes (q m n : ℕ) := W q*cells (m+1) n
def flatten (m : ℕ) := catAll (List.ofFn (fun i : Fin m => Expr.reg i.val))
noncomputable def packedPass (q m n : ℕ) := seq (SigmaParallel.stage (ThresholdSpanDynamicPass.machine q (m+1) n))
  (route (List.replicate (cells (m+1) n) (W q)) (flatten (cells (m+1) n)))
theorem packed_run (r : Row (ZMod q) n) (rs : Rows q m n) :
    (packedPass q m n).M.run (encodeTuple (ThresholdSpanDynamicPass.input r rs))=
    PMF.pure (data (fun i => eliminate r (rs i))) := by
  let xs := List.ofFn (fun z : Fin (cells (m+1) n) => word q (entries (fun i => eliminate r (rs i)) z).val)
  have h := ThresholdSpanDynamicPass.run r rs
  change _=PMF.pure (encodeTuple xs) at h
  rw [packedPass,followed _ _ _ _ h,route_run _ _ _ (by simp only [xs,List.map_ofFn,Function.comp_def,word,AdditivePad.word,length_toBits,List.ofFn_const,W])]
  simp [flatten,cat_eval,List.map_ofFn,Function.comp_def,xs,eval,data,pack];rfl
def fSizes (q m n : ℕ) := [rowBytes q m n,rowBytes q m n]
def bSizes (q m n : ℕ) := [rowBytes q m n,1,W q*n]
def argument (q m n : ℕ) := tuple [headCoeff q m n 0,shifted q m n 0,headRow q m n 0]
noncomputable def forward (q m n : ℕ) :=
  let ks := fSizes q m n
  seq (save ks (argument q m n) (packedPass q m n)) (route (rowBytes q m n::ks) (tuple [.reg 0,pushed q m n 1 2]))
theorem forward_run (a h : Rows q m n) :
    (forward q m n).M.run (encodeTuple [data a,data h])=
    PMF.pure (encodeTuple [data (fun i => eliminate (a 0) (shift a i)),data (push (a 0) h)]) := by
  let fs := [data a,data h]
  have he := extracted a fs 0 rfl
  have arg := packed_run (a 0) (shift a)
  have hs : fs.map List.length=fSizes q m n := by simp [fs,data,fSizes,rowBytes]
  have enter := save_run (fSizes q m n) (argument q m n) (packedPass q m n) fs _ hs (by
    change (packedPass q m n).M.run (encodeTuple [pack (W q) (a 0).1,data (shift a),pack (W q) (aug (a 0))])= _ at arg
    simpa only [argument,eval_tuple,List.map_cons,List.map_nil,he.1,he.2.1,shift_eval a fs 0 rfl] using arg)
  rw [forward,followed _ _ _ _ enter,route_run _ _ _ (by simp [hs,rowBytes,data])]
  simp only [eval_tuple,List.map_cons,List.map_nil,push_eval a h ((data fun i => eliminate (a 0) (shift a i))::fs) 1 2 rfl rfl,eval]
  rfl
def bArg (q m n : ℕ) := tuple [headCoeff q m n 0,.reg 2,headRhs q m n 0,.reg 1]
noncomputable def backward (q m n : ℕ) [Fact q.Prime] := seq
  (save (bSizes q m n) (bArg q m n) (ThresholdSpanDynamicRestore.machine q n))
  (route (ThresholdSpanSolverStep.outSize q n::bSizes q m n) (.cat (.framed (shifted q m n 1)) (.reg 0)))
theorem backward_run (h : Rows q m n) (ok : Bool) (x : Fin n → ZMod q) :
    (backward q m n).M.run (encodeTuple [data h,[ok],pack (W q) x])=PMF.pure (encodeTuple
      [data (shift h),[ThresholdSpanDynamicRestore.resultFlag (h 0) ok],pack (W q) (ThresholdSpanDynamicRestore.resultVec (h 0) x)]) := by
  let fs := [data h,[ok],pack (W q) x]
  have he := extracted h fs 0 rfl
  have hs : fs.map List.length=bSizes q m n := by simp [fs,data,bSizes,rowBytes]
  have enter := save_run _ (bArg q m n) _ fs _ hs (by
    simp only [bArg,eval_tuple,List.map_cons,List.map_nil,he.2.1,he.2.2.1,eval]
    exact ThresholdSpanDynamicRestore.run (h 0) x ok)
  rw [backward,followed _ _ _ _ enter,route_run _ _ _ (by simp [hs,ThresholdSpanSolverStep.length])]
  simp only [eval,shift_eval h (ThresholdSpanSolverStep.output (ThresholdSpanDynamicRestore.resultFlag (h 0) ok) (ThresholdSpanDynamicRestore.resultVec (h 0) x)::fs) 1 rfl]
  rfl
end Foundations.ThresholdSpanBufferTape
