import Definitions.Def_Foundations_ThresholdSpanPackedAffine
import Definitions.Def_Foundations_ThresholdSpanReverseStack

/-! One reverse pivot step reads the entire pivot equation and the current
solution vector. The tape computes the residual, divides by the pivot,
and replaces the selected solution coordinate. -/
namespace Foundations.ThresholdSpanRestoreTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashStages RSAHashWires ShamirRoot CurveField
open ThresholdSpanReverseStack ThresholdSpanEliminate
open PrimeShamirTapeSchemes (pack)
open ThresholdSpanPackedAffine (catAll cat_eval)
open ThresholdSpanMatrixPass (get)
variable {n q : ℕ} [Fact q.Prime]

def lens (w n : ℕ) := [w*n,w*n,w]
def argDot (q n : ℕ) := tuple [.reg 0,.literal (pack (W q) (fun _ : Fin n => (0 : ZMod q))),.reg 1]
def delta (q : ℕ) := tuple [.literal (word q 1),.reg 3,.literal (word q 1),.reg 0]
def newX (q : ℕ) (j : Fin n) := tuple [get (W q) 2 j,.reg 0,.literal (word q 1),get (W q) 3 j]
def splice (q : ℕ) (j : Fin n) := catAll (List.ofFn (fun i => if j=i then .reg 0 else get (W q) 4 i))
noncomputable def machine (q : ℕ) [Fact q.Prime] (j : Fin n) :=
  let w := W q
  let ks := lens w n
  seq (save ks (argDot q n) (SigmaParallel.stage (ThresholdSpanPackedAffine.dot q w n)))
    (seq (save (w::ks) (delta q) (ThresholdSpanPivotTape.cell q))
      (seq (save (w::w::ks) (newX q j) (ThresholdSpanPivotTape.cell q))
        (route (w::w::w::ks) (splice q j))))
theorem run (r : Row (ZMod q) n) (x : Fin n → ZMod q) (j : Fin n) (hn : r.1 j≠0) :
    (machine q j).M.run (encodeTuple [pack (W q) r.1,pack (W q) x,word q r.2.val])=
      PMF.pure (pack (W q) (restore x (r,j))) := by
  let w := W q
  let data := [pack w r.1,pack w x,word q r.2.val]
  have sizes : data.map List.length=lens w n := by simp [data,lens,word,AdditivePad.word,w]
  have room : 2*q≤2^w := by have := Nat.lt_size_self q;change 2*q≤2^(q.size+1);rw [pow_succ];omega
  let z := dot r.1 x
  let e := z-r.2
  let v := x j-(e/r.1 j)*1
  have h₁ := save_run (lens w n) (argDot q n) (SigmaParallel.stage (ThresholdSpanPackedAffine.dot q w n))
    data (word q z.val) sizes (by simpa [argDot,eval_tuple,eval,data,SigmaParallel.stage,z,w,word,AdditivePad.word] using ThresholdSpanPackedAffine.dot_run w room r.1 x)
  have h₂ := save_run (w::lens w n) (delta q) (ThresholdSpanPivotTape.cell q) (word q z.val::data) (word q e.val)
    (by simp [sizes,word,AdditivePad.word,w]) (by
      have h := ThresholdSpanPivotTape.run (1 : ZMod q) r.2 1 z one_ne_zero
      simp only [div_one,mul_one] at h
      simpa [delta,eval_tuple,data,eval,ThresholdSpanPivotTape.arg,fields,ZMod.val_one] using h)
  have h₃ := save_run (w::w::lens w n) (newX q j) (ThresholdSpanPivotTape.cell q)
    (word q e.val::word q z.val::data) (word q v.val) (by simp [sizes,word,AdditivePad.word,w]) (by
      have h := ThresholdSpanPivotTape.run (r.1 j) e 1 (x j) hn
      simpa [v,newX,ThresholdSpanMatrixPass.get,eval_tuple,data,eval,ThresholdGSFlatVector.slice,
        ThresholdSpanPivotTape.arg,fields,ZMod.val_one,w,word,AdditivePad.word] using h)
  rw [machine,followed _ _ _ _ h₁,followed _ _ _ _ h₂,followed _ _ _ _ h₃,route_run _ _ _ (by simp [sizes,word,AdditivePad.word,w])]
  apply congrArg PMF.pure
  rw [splice,cat_eval,List.map_ofFn]
  unfold pack
  congr 1
  apply congrArg List.ofFn
  funext i
  by_cases hi : j=i
  · subst i
    simp only [if_pos rfl,Function.comp_apply,restore,put,materialize_apply,eval,data,List.getElem?_cons_zero,Option.getD_some]
    congr 2
    dsimp [v,e,z]
    ring <;> rfl
  · simp [hi,data,ThresholdSpanMatrixPass.get,eval,restore,put,ThresholdGSFlatVector.slice,w]
end Foundations.ThresholdSpanRestoreTape
