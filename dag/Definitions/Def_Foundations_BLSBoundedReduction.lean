import Definitions.Def_Foundations_BLSOnlineLoss
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Bool

/-! # BLS reduction with bounded samplers for marks and masks -/
namespace Foundations.BLSBoundedReduction
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSBoundedSampler BLSOnlineLoss
open scoped ENNReal

noncomputable def keep (t : ℕ) := ENNReal.ofReal (1-(1/2:ℝ)^t)

theorem keep_le (t : ℕ) : keep t ≤ 1 := by
  rw [keep,ENNReal.ofReal_le_one]
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) t]

theorem fin (n t : ℕ) [NeZero n] :
    Dominates (keep t) (Probability.PMF.uniformOfFintype (Fin n)) (boundedFin n t) := by
  intro j
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
    (PMF.apply_ne_top _ _)).mp
  change ((keep t) * Probability.PMF.uniformOfFintype (Fin n) j).toReal ≤ _
  rw [ENNReal.toReal_mul,keep,ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))]
  exact fin_mass n t j

def mark (Q : ℕ) (i : Fin (Q+1)) := decide (i=0)

theorem ideal_mark (Q : ℕ) :
    (Probability.PMF.uniformOfFintype (Fin (Q+1))).map (mark Q) = BLSMarking.coin Q := by
  let D := (Probability.PMF.uniformOfFintype (Fin (Q+1))).map (mark Q)
  have ht : D true = BLSMarking.coin Q true := by
    simp [D,mark,Probability.PMF.map_decide_eq_apply_true,
      Probability.PMF.uniformOfFintype_apply,BLSMarking.coin,BLSMarking.rate,ENNReal.coe_div]
  ext b
  cases b
  · apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    have l := Probability.PMF.toReal_true_add_toReal_false D
    have r := Probability.PMF.toReal_true_add_toReal_false (BLSMarking.coin Q)
    rw [ht] at l
    change (D false).toReal = _
    linarith
  · exact ht

noncomputable def entries (P : Certified.Params) (Q t : ℕ) :=
  ((boundedFin (Q+1) t).map (mark Q)).bind fun b => (boundedFin P.val.q t).map (b,·)

theorem local_mass (P : Certified.Params) (Q t : ℕ) :
    Dominates (keep t*keep t) (privateLaw P (BLSMarking.coin Q)) (entries P Q t) := by
  rw [privateLaw,←ideal_mark]
  exact bind (map (fin _ _) _) (fun _ => map (fin _ _) _)

theorem solver_mass {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
    (Q t : ℕ) (A : Machine 2) (u v : BasePoint) (pk : Word) :
    Dominates ((keep t*keep t)^(A.time+1)) (BLSReference.solver P code Q A u v pk)
      (BLSOnlineReduction.solve P code (entries P Q t) Q A u v pk) :=
  online P code Q A u v pk (mul_le_one₀ (keep_le _) zero_le (keep_le _)) _ (local_mass P Q t)

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def onInput (P : Certified.Params) (code : I ↪ Word) (Q t : ℕ) (A : Machine 2)
    (w : Word) := 
  let n := 2*P.val.curve.width+1
  let k := 4*P.val.curve.width+1
  BLSOnlineReduction.solve P code (entries P Q t) Q A
    (BLSExtraction.readPoint P (w.take n)) (BLSExtraction.readPoint P (w.drop (n+k))) ((w.drop n).take k)

open Classical in
noncomputable def success (P : Certified.Params) (code : I ↪ Word) (Q t : ℕ) (A : Machine 2) :=
  (Pairing.coCDHLaw P.val).bind fun (w,S) =>
    (onInput P code Q t A w).map fun v => decide (v ∈ S)

theorem bounded_challenger (P : Certified.Params) (code : I ↪ Word) (Q t : ℕ) (A : Machine 2) :
    ((keep t*keep t)^(A.time+1)).toReal *
      prob (BLSForgery.experiment P code Q A) (BLSMarking.eligible Q) ≤
    2.72*((Q:ℝ)+1)*((success P code Q t A) true).toReal := by
  classical
  let r := (keep t*keep t)^(A.time+1)
  have h : Dominates r (BLSReference.challengerSuccess P code Q A) (success P code Q t A) := by
    unfold BLSReference.challengerSuccess success
    rw [←one_mul r]
    apply bind (same 1 le_rfl _)
    intro x
    exact map (solver_mass P code Q t A _ _ _) _
  have hr := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (h true)
  rw [ENNReal.toReal_mul] at hr
  calc
    _ ≤ r.toReal*(2.72*((Q:ℝ)+1)*((BLSReference.challengerSuccess P code Q A) true).toReal) :=
      mul_le_mul_of_nonneg_left (BLSReference.challenger_bound ..) ENNReal.toReal_nonneg
    _ = (2.72*((Q:ℝ)+1))*(r.toReal*((BLSReference.challengerSuccess P code Q A) true).toReal) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

/-- Logarithmic retry budget for the entire adaptive execution. -/
def precision (n : ℕ) := (n+1).log2+1+15

theorem survival (n : ℕ) : (1-1/16384 : ℝ) ≤
    ((keep (precision n)*keep (precision n))^(n+1)).toReal := by
  let t := precision n
  let e := (1/2:ℝ)^t
  have he : e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn : (n+1 : ℝ) ≤ (2:ℝ)^((n+1).log2+1) := by
    exact_mod_cast (Nat.lt_log2_self (n := n+1)).le
  have small : (2*(n+1):ℝ)*e ≤ 1/16384 := by
    dsimp only [e,t,precision]
    rw [one_div,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity),pow_add]
    norm_num
    linarith
  have h := one_add_mul_le_pow (a := -e) (by linarith : -2 ≤ -e) (2*(n+1))
  rw [Nat.cast_mul,Nat.cast_two,Nat.cast_add_one] at h
  change _ ≤ ((keep t*keep t)^(n+1)).toReal
  rw [ENNReal.toReal_pow,ENNReal.toReal_mul,keep,ENNReal.toReal_ofReal (sub_nonneg.mpr he),
    ←sq,←pow_mul]
  change _ ≤ (1-e)^(2*(n+1))
  linarith [show (1-e)^(2*(n+1)) = (1+ -e)^(2*(n+1)) by rw [sub_eq_add_neg]]

theorem finite_challenger (P : Certified.Params) (code : I ↪ Word) (Q : ℕ) (A : Machine 2) :
    prob (BLSForgery.experiment P code Q A) (BLSMarking.eligible Q) ≤
      2.721*((Q:ℝ)+1)*((success P code Q (precision A.time) A) true).toReal := by
  have h := bounded_challenger P code Q (precision A.time) A
  have lower := mul_le_mul_of_nonneg_right (survival A.time)
    (show 0 ≤ prob (BLSForgery.experiment P code Q A) (BLSMarking.eligible Q) from ENNReal.toReal_nonneg)
  have hn : 0 ≤ ((Q:ℝ)+1)*((success P code Q (precision A.time) A) true).toReal := by positivity
  linarith only [lower.trans h,hn]

end Foundations.BLSBoundedReduction
