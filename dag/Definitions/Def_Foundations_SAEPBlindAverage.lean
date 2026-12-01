import Definitions.Def_Foundations_SAEPBlindPredictor
import Definitions.Def_Foundations_SAEPEuclideanClock

/-! # Independent RSA blinders and the loss from exceptional ratios -/
namespace Foundations.SAEPBlindAverage
open SAEPBlindPredictor SAEPTwoBlocks SAEPRecoverRSA SAEPAffineRecovery
open scoped ENNReal
variable {N : ℕ} [NeZero N]

def ratio (b c : (ZMod N)ˣ) : ZMod N := (c : ZMod N)*(↑b⁻¹ : ZMod N)

noncomputable def experiment (μ : PMF (ZMod N)ˣ) (P : ZMod N → PMF ℕ) (y : ZMod N) (e k : ℕ) :=
  μ.bind fun b => μ.bind fun c => predict P y e k b (ratio b c)

noncomputable def penalty (μ : PMF (ZMod N)ˣ) (k : ℕ) : ℝ≥0∞ :=
  ∑' b,μ b * ∑' c,μ c * (if ratio b c∈exceptional N (bound N k) then 1 else 0)

noncomputable def score (μ : PMF (ZMod N)ˣ) (P : ZMod N → PMF ℕ) (x : ZMod N) (e k : ℕ) :=
  ∑' b,μ b * P ((b*x)^e) ((b*x).val%2^k)

theorem squared {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (e k : ℕ) (bp : bound (p*q) k≤p) (bq : bound (p*q) k≤q)
    (unit : IsUnit ((2:ZMod (p*q))^k)) (x : ZMod (p*q)) (μ : PMF (ZMod (p*q))ˣ)
    (P : ZMod (p*q) → PMF ℕ) :
    score μ P x e k ^ 2 ≤ experiment μ P (x^e) e k (some x) + penalty μ k := by
  classical
  let s := fun b : (ZMod (p*q))ˣ => P ((b*x)^e) ((b*x).val%2^k)
  let val := fun b c => predict P (x^e) e k b (ratio b c) (some x)
  let bad := fun b c => if ratio b c∈exceptional (p*q) (bound (p*q) k) then (1:ℝ≥0∞) else 0
  have pair (b c) : s b*s c≤val b c+bad b c := by
    by_cases h : ratio b c∈exceptional (p*q) (bound (p*q) k)
    · have small (d) : s d ≤ 1 := PMF.coe_le_one _ _
      exact (mul_le_mul (small b) (small c) (by positivity) (by positivity)).trans
        (by simp [bad,h])
    · have hit := success hp hq e k bp bq unit x b (ratio b c) h P
      have cancel : ratio b c*(b*x)=c*x := by simp [ratio,mul_assoc,←mul_assoc (↑b⁻¹ : ZMod (p*q)) (↑b : ZMod (p*q)) x]
      simpa [val,bad,h,s,cancel] using hit
  rw [pow_two]
  change (∑' b,μ b*s b)*(∑' c,μ c*s c) ≤ _
  rw [←ENNReal.tsum_mul_right]
  simp only [experiment,PMF.bind_apply,penalty,←ENNReal.tsum_add]
  apply tsum_le_tsum;intro b
  dsimp only
  rw [mul_assoc,←mul_add]
  apply mul_le_mul_right
  rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_add]
  apply tsum_le_tsum;intro c
  dsimp only
  rw [mul_left_comm,←mul_add]
  exact mul_le_mul_right (pair b c) _

def clockedFinish (k : ℕ) (b : (ZMod N)ˣ) (a : ZMod N) (r s : ℕ) :=
  let offset := (a*r-s)*((2:ZMod N)^k)⁻¹
  (SAEPEuclideanClock.decoder N a.val offset.val (bound N k)).map fun v =>
    (↑b⁻¹ : ZMod N)*(((r:ℤ)+2^k*v : ℤ) : ZMod N)

theorem finish_law (k : ℕ) (b : (ZMod N)ˣ) (a : ZMod N) (r s : ℕ) :
    clockedFinish k b a r s=finish k b a r s := by
  simp only [clockedFinish,finish,decode,SAEPEuclideanClock.law]
  cases SAEPShortSolver.recover N a.val ((a*r-s)*((2:ZMod N)^k)⁻¹).val (bound N k) <;> rfl
end Foundations.SAEPBlindAverage
