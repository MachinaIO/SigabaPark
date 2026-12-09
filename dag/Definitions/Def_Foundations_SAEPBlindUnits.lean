import Definitions.Def_Foundations_SAEPBlindAverage

/-! # Exceptional multiplier loss under uniform unit blinding -/
namespace Foundations.SAEPBlindUnits
open Cslib Cslib.Probability SAEPBlindAverage SAEPAffineRecovery SAEPTwoBlocks
open scoped ENNReal
variable {N : ℕ} [NeZero N]
noncomputable def units (N : ℕ) [NeZero N] := Probability.PMF.uniformOfFintype (ZMod N)ˣ

theorem injective (b : (ZMod N)ˣ) : Function.Injective (ratio b) := by
  intro u v eq
  have h := congrArg (fun t : ZMod N => t*(b : ZMod N)) eq
  apply Units.ext
  simpa [ratio,mul_assoc] using h

theorem penalty_le (k : ℕ) : penalty (units N) k ≤
    (((2*bound N k-1)^2:ℕ):ℝ≥0∞)/(Fintype.card (ZMod N)ˣ:ℝ≥0∞) := by
  classical
  let E := exceptional N (bound N k)
  let C : ℝ≥0∞ := (((2*bound N k-1)^2:ℕ):ℝ≥0∞)/(Fintype.card (ZMod N)ˣ:ℝ≥0∞)
  have row (b : (ZMod N)ˣ) :
      (∑' c,units N c * (if ratio b c∈E then (1:ℝ≥0∞) else 0))≤C := by
    let S : Finset (ZMod N)ˣ := Finset.univ.filter (fun c => ratio b c∈E)
    have card : S.card≤(2*bound N k-1)^2 :=
      (Finset.card_le_card_of_injOn (ratio b) (fun c hc => (Finset.mem_filter.mp hc).2)
        (injective b).injOn).trans (card_le N (bound N k))
    rw [tsum_fintype]
    simp only [units,Probability.PMF.uniformOfFintype_apply,mul_ite,mul_one,mul_zero,←Finset.sum_filter]
    change (∑ _ ∈ S, _)≤_
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast card : (S.card:ℝ≥0∞)≤(((2*bound N k-1)^2:ℕ):ℝ≥0∞)) _
  unfold penalty
  calc _ ≤ ∑' b,units N b*C := tsum_le_tsum (fun b => mul_le_mul_right (row b) _)
       _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem score_eq (x : (ZMod N)ˣ) (P : ZMod N → PMF ℕ) (e k : ℕ) :
    score (units N) P (↑x) e k=score (units N) P 1 e k := by
  classical
  let f := fun u : (ZMod N)ˣ => P ((u:ZMod N)^e) ((u:ZMod N).val%2^k)
  have perm := (Equiv.mulRight x).tsum_eq
    (fun u : (ZMod N)ˣ => (Fintype.card (ZMod N)ˣ:ℝ≥0∞)⁻¹ * f u)
  simpa [score,units,Probability.PMF.uniformOfFintype_apply,f] using perm
theorem recovery {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (e k : ℕ) (bp : bound (p*q) k≤p) (bq : bound (p*q) k≤q)
    (unit : IsUnit ((2:ZMod (p*q))^k)) (x : (ZMod (p*q))ˣ) (P : ZMod (p*q) → PMF ℕ) :
    score (units (p*q)) P 1 e k ^ 2 ≤
      experiment (units (p*q)) P ((x : ZMod (p*q))^e) e k (some (x : ZMod (p*q))) +
      (((2*bound (p*q) k-1)^2:ℕ):ℝ≥0∞)/(Fintype.card (ZMod (p*q))ˣ:ℝ≥0∞) := by
  rw [←score_eq x P e k]
  exact (squared hp hq e k bp bq unit x (units (p*q)) P).trans (add_le_add le_rfl (penalty_le (N:=p*q) k))
end Foundations.SAEPBlindUnits
