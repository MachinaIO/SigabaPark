import Definitions.Def_Foundations_ThresholdBLSChoiceKernel
import Definitions.Def_Foundations_ThresholdBLSRuntimeMatrix

/-! The runtime augmented matrix computes every source row at an arbitrary secret and mask,
including zero padding outside the actual owner roster. -/
namespace Foundations.ThresholdBLSPackedRows
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ThresholdSpanEliminate ThresholdSpanTape ThresholdBLSShapePacket ThresholdBLSRectangularKernel
open ThresholdBLSKernelLayout ThresholdBLSGroupedKernel ThresholdBLSSelection PrimeShamirTapeSchemes
variable {q n d D R : ℕ} [Fact q.Prime]

theorem rowDot (f : Linear q d) (hd : d≤D) (a : ZMod q) (x : Fin D → ZMod q) :
    dot (augmented (padded D (equation f))) (Fin.lastCases (-a) x)=f (a,restrict hd x) := by
  rw [←coefficients_eval]
  change (∑ j,augmented (padded D (equation f)) j * Fin.lastCases (-a) x j)=_
  rw [Fin.sum_univ_castSucc]
  simp only [augmented,Fin.lastCases_castSucc,Fin.lastCases_last,padded,equation,neg_mul_neg]
  change dot (extend D (coefficients f).2) x + _ = _
  rw [dotPadded hd]
  unfold PrimeShamirWords.eval dot
  ring

variable (counts : (n d : ℕ) → Fin n → ℕ) (M : (n d : ℕ) → Row (counts n d) → Linear q d)
noncomputable def values (hd : d≤D) (a : ZMod q) (x : Fin D → ZMod q) (j : Fin R) : ZMod q :=
  ((ThresholdBLSGroupReply.order (counts n d))[j.val]?).elim 0 (fun r => M n d r (a,restrict hd x))

theorem evaluate (w : ℕ) (hw : 2*q≤2^w) (hd : d≤D) (a : ZMod q) (x : Fin D → ZMod q) :
    (ThresholdBLSRuntimeMatrix.machine q w R (D+1)).run (encodeTuple [
      dense w (matrix counts M n d D R), pack w x ++ toBits w (-a).val]) =
      PMF.pure (pack w (values (R:=R) (n:=n) counts M hd a x)) := by
  let rs := matrix counts M n d D R
  have denseEq : dense w rs=ThresholdBLSRuntimeMatrix.raw w (fun j => augmented (rs j)) := by
    rw [matrix_word];simp [ThresholdBLSRuntimeMatrix.raw,List.map_ofFn,Function.comp_def,row_word]
  have vectorEq : pack w (Fin.lastCases (-a) x)=pack w x ++ toBits w (-a).val := by
    unfold pack;rw [List.ofFn_succ'];simp
  rw [←vectorEq,show dense w (matrix counts M n d D R)=_ from denseEq,
    ThresholdBLSRuntimeMatrix.run _ hw]
  congr 2
  funext j
  change dot (augmented (((ThresholdBLSGroupReply.order (counts n d))[j.val]?).elim (0,0)
    (fun r => padded D (equation (M n d r))))) _=_
  unfold values
  cases h : (ThresholdBLSGroupReply.order (counts n d))[j.val]? with
  | some r => exact rowDot _ hd a x
  | none =>
    simp [dot,augmented,Fin.sum_univ_castSucc]
end Foundations.ThresholdBLSPackedRows
