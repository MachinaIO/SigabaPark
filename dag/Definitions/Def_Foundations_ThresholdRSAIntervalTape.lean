import Definitions.Def_Foundations_PrimeShamirLinearWords
import Definitions.Def_Foundations_ThresholdRSAThreeFullCPA
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.PMF.Expect

/-! Bounded fair-bit sampling of both private masks in the RSA reduction.
A pair of raw words represents the two positive integers by storing their
zero-based offsets. The modulus for sampling masks is n squared and may be
composite. The reported error covers the complete subsequent experiment. -/
namespace Foundations.ThresholdRSAIntervalTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Probability Cslib.Probability.PMF PrimeShamirWords
open scoped ENNReal
variable {n : ℕ} [NeZero n]

def form (m : ℕ) (j : Fin 2) : Form m 2 := (0,fun i => if i=j then 1 else 0)
def serialize {m : ℕ} [NeZero m] (w : ℕ) (z : Fin 2 → ZMod m) := toBits w (z 0).val++toBits w (z 1).val
def offsets {m : ℕ} [NeZero m] (z : Fin 2 → ZMod m) : ℤ × ℤ := ((z 0).val+1,(z 1).val+1)
def decode (w : ℕ) (s : List Bool) : ℤ × ℤ := (val (s.take w)+1,val (s.drop w)+1)
noncomputable def machine (n w b : ℕ) [NeZero n] := dealer w b [form (n^2) 0,form (n^2) 1]

theorem law {w : ℕ} (hw : 2*(n^2)≤2^w) (b : ℕ) :
    (machine n w b).run (toBits w 0)=(LinearSigma.draws (n^2) b 2).map (serialize w) := by
  have h := deal (q := n^2) hw b [form (n^2) 0,form (n^2) 1] (toBits w 0) (length_toBits ..)
  rw [machine,h]
  apply congrArg (fun f : (Fin 2 → ZMod (n^2)) → List Bool => (LinearSigma.draws (n^2) b 2).map f)
  funext z
  simp [PrimeShamirWords.output,form,eval,serialize,Fin.sum_univ_two]

theorem read_mask {w : ℕ} (hw : 2*(n^2)≤2^w) (z : Fin 2 → ZMod (n^2)) :
    decode w (serialize w z)=offsets z := by
  have h : n^2≤2^w := by omega
  simp [decode,serialize,offsets,ModArith.toBits_lt_val ((z 0).val_lt.trans_le h),
    ModArith.toBits_lt_val ((z 1).val_lt.trans_le h)]

theorem cost (w b : ℕ) : (machine n w b).cost ≤ 1000000000000000000*
    (w+PrimeShamirTape.work w (w+b*2) 2 (b*2)+10)^3 := dealer_cost ..

theorem residues_close {m : ℕ} [NeZero m] (b k : ℕ) :
    CloseTo (LinearSigma.draws m b k) (uniformOfFintype (Fin k → ZMod m)) ((k:ℝ≥0∞)*((m:ℝ≥0∞)/2^b)) := by
  let U := uniformOfFintype (Fin k → ZMod m)
  let μ := LinearSigma.draws m b k
  have he (v : Fin k → ZMod m) : CloseTo μ (μ.map (·+v)) ((k:ℝ≥0∞)*((m:ℝ≥0∞)/2^b)) := by
    have h := LinearSigma.draws_shift b k v id
    simp only [id_eq,PMF.map_id] at h
    exact fun E => (h E).1
  have h := CloseTo.bind_right U (fun v _ => he v)
  rw [PMF.bind_const] at h
  have absorb (r : Fin k → ZMod m) : U.map (r+·)=U := uniformOfFintype_map_equiv (Equiv.addLeft r)
  have eq : (U.bind fun v => μ.map (·+v))=U := by
    simp_rw [← PMF.bind_pure_comp];rw [PMF.bind_comm];change (μ.bind fun r => U.map (r+·))=U
    simp only [absorb,PMF.bind_const]
  simpa only [eq] using h

theorem experiment {w : ℕ} (hw : 2*(n^2)≤2^w) (b : ℕ) {α : Type} (finish : ℤ × ℤ → PMF α) :
    CloseTo (((machine n w b).run (toBits w 0)).bind (fun s => finish (decode w s)))
      ((uniformOfFintype (Fin 2 → ZMod (n^2))).bind (fun z => finish (offsets z)))
      (2*((n^2:ℕ):ℝ≥0∞)/2^b) := by
  rw [law hw,PMF.bind_map]
  simpa only [Function.comp_def,read_mask hw,Nat.cast_ofNat,mul_div_assoc] using
    (residues_close (m:=n^2) b 2).bind_left (fun z => finish (offsets z))

end Foundations.ThresholdRSAIntervalTape
