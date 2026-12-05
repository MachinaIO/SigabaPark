import Definitions.Def_Foundations_BLSBoundedSampler
import Definitions.Def_Foundations_BLSMarking

/-! # Pointwise survival of bounded BLS samples

Every residue receives its full uniform mass multiplied by the probability
that a candidate was accepted. Returning zero on timeout can only add mass
there. This multiplicative comparison applies to rare forgery events. -/
namespace Foundations.BLSBoundedSampler
open SigabaNeo Cslib RSATDF RSA Pairing BLSGroupROM
open scoped ENNReal

noncomputable def failure (w n : ℕ) := (rejMass (uniformBelow (2^w)) (Finset.range n)).toReal

theorem accepted (w n t j : ℕ) (hn : n < 2^w) (hj : j<n) :
    (scan w n t (some j)).toReal = (1 - (failure w n)^t) / n := by
  let c := uniformBelow (2^w)
  let S := Finset.range n
  let M := 2^w
  have hm : (0:ℝ)<M := by dsimp [M];positivity
  have nr : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt hj
  have h := card_mul_add_rejMass c S (M:ℝ≥0∞)⁻¹
    (fun a ha => uniformBelow_apply_of_lt ((Finset.mem_range.mp ha).trans hn))
  have re : rejMass c S ≠ ⊤ := by intro ht; simp [ht] at h
  have fi : (S.card : ℝ≥0∞)*(M:ℝ≥0∞)⁻¹ ≠ ⊤ := by finiteness
  have prob := congrArg ENNReal.toReal h
  change (↑S.card * (M:ℝ≥0∞)⁻¹ + rejMass c S).toReal = (1:ℝ≥0∞).toReal at prob
  rw [ENNReal.toReal_add fi re] at prob
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_one,S,Finset.card_range] at prob
  change (n:ℝ)*(M:ℝ)⁻¹ + failure w n = 1 at prob
  have first : (∑' a, if a∈S then c a * (PMF.pure (some a) : PMF (Option ℕ)) (some j) else 0) =
      (M:ℝ≥0∞)⁻¹ := by
    rw [tsum_eq_single j]
    · simp [S,hj,c,M,uniformBelow_apply_of_lt (hj.trans hn)]
    · intro a ha;split_ifs <;> simp [PMF.pure_apply,Ne.symm ha]
  induction t with
  | zero => simp [scan,tryLoop_zero,PMF.pure_apply]
  | succ t ih =>
    change (tryLoop c S (t+1) (some j)).toReal = _
    rw [tryLoop_succ,tryStep_apply,first,ENNReal.toReal_add (by finiteness)
      (ENNReal.mul_ne_top re (PMF.apply_ne_top _ _)),ENNReal.toReal_mul,
      ENNReal.toReal_inv,ENNReal.toReal_natCast]
    change (M:ℝ)⁻¹ + failure w n * (scan w n t (some j)).toReal = _
    rw [ih,pow_succ]
    field_simp [nr.ne',hm.ne'] at prob ⊢
    nlinarith

theorem residue (n t j : ℕ) (hj : j<n) :
    (1-(1/2:ℝ)^t) * (uniformBelow n j).toReal ≤ (draws (n.log2+1) n t j).toReal := by
  classical
  let w := n.log2+1
  have h := timeout n t (Nat.zero_lt_of_lt hj)
  have f := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) h
  rw [scan,tryLoop_none,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)] at f
  change (failure w n)^t ≤ _ at f
  have keep : scan w n t (some j) ≤ draws w n t j := by
    rw [draws,PMF.map_apply]
    apply le_trans _ (ENNReal.le_tsum (f := _) (some j))
    simp

  have k := ENNReal.toReal_mono (PMF.apply_ne_top _ _) keep
  rw [accepted _ _ _ _ Nat.lt_log2_self hj] at k
  rw [uniformBelow_apply_of_lt hj,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left f _) (by positivity)).trans (by simpa [div_eq_mul_inv] using k)

noncomputable def boundedFin (n t : ℕ) [NeZero n] : PMF (Fin n) :=
  (draws (n.log2+1) n t).map (fun j => Fin.ofNat n j)

theorem machine_fin (n t : ℕ) [NeZero n] :
    (machine (n.log2+1) t).run (input (n.log2+1) n) =
      (boundedFin n t).map (fun a => word (n.log2+1) a.val) := by
  rw [run _ _ _ (by omega) Nat.lt_log2_self,boundedFin,PMF.map_comp]
  apply FSI.map_congr_support'
  intro j hj
  rw [draws,PMF.mem_support_map_iff] at hj
  obtain ⟨x,hx,rfl⟩ := hj
  have h : x.getD 0 < n := by
    cases x with
    | none => exact Nat.pos_of_ne_zero (NeZero.ne _)
    | some v =>
      exact Finset.mem_range.mp (MachineLemmas.mem_support_tryLoop_some _ _ _ hx)
  simp [Function.comp_def,Fin.ofNat,Nat.mod_eq_of_lt h]

theorem fin_mass (n t : ℕ) [NeZero n] (j : Fin n) :
    (1-(1/2:ℝ)^t)*(Probability.PMF.uniformOfFintype (Fin n) j).toReal ≤ (boundedFin n t j).toReal := by
  classical
  have h := residue n t j.val j.isLt
  rw [uniformBelow_apply_of_lt j.isLt] at h
  rw [Probability.PMF.uniformOfFintype_apply,Fintype.card_fin]
  apply h.trans
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [boundedFin,PMF.map_apply]
  have hz : Fin.ofNat n j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  apply le_trans _ (ENNReal.le_tsum (f := _) j.val)
  simp [hz]


end Foundations.BLSBoundedSampler
