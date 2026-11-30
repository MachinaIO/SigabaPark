import Definitions.Def_Foundations_Game

/-! # Bounded retries in multi-extraction

Boneh–Shoup v0.6, Theorem 19.24, pp. 798–800. Fix the coins and challenges
up to one commitment. A fresh continuation independently picks one of N challenges;
a productive continuation repeats the old challenge with mass at most 1/N.
The truncated geometric waiting time counts replays including the successful one.
-/
namespace Foundations.SigmaReplay
/-- Expected number of independent retries up to the cap, for single-trial success p. -/
def waiting (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1+(1-p)*waiting p n

theorem waiting_nonneg (p : ℝ) (hp : p≤1) (n : ℕ) : 0≤waiting p n := by
  induction n with
  | zero => rfl
  | succ n ih => exact add_nonneg zero_le_one (mul_nonneg (by linarith) ih)

theorem waiting_le_cap (p : ℝ) (hp : 0≤p) (hp' : p≤1) (n : ℕ) : waiting p n ≤ n := by
  induction n with
  | zero => simp [waiting]
  | succ n ih =>
    simp only [waiting,Nat.cast_succ]
    nlinarith [mul_nonneg hp (waiting_nonneg p hp' n)]

theorem waiting_mass (p : ℝ) (hp : 0≤p) (hp' : p≤1) (n : ℕ) : p*waiting p n ≤ 1 := by
  induction n with
  | zero => simp [waiting]
  | succ n ih =>
    simp only [waiting]
    nlinarith [mul_nonneg (show 0≤1-p by linarith) (show 0≤1-p*waiting p n by linarith)]

/-- An initial output is present with probability γ. Conditional on its challenge,
the chance of a usable independent rerun is at least γ - 1/N. -/
theorem per_query (N K : ℕ) (hN : 0<N) (hK : K≤N) (γ p : ℝ)
    (hγ : 0≤γ) (hp : 0≤p) (hp' : p≤1) (hit : γ-1/(N:ℝ)≤p) :
    γ*waiting p K ≤ 2 := by
  have npos : (0:ℝ)<N := by exact_mod_cast hN
  by_cases small : γ<2/(N:ℝ)
  · have hk : waiting p K ≤ N := (waiting_le_cap p hp hp' K).trans (by exact_mod_cast hK)
    exact (mul_le_mul_of_nonneg_left hk hγ).trans (le_of_lt ((lt_div_iff₀ npos).mp small))
  · simp only [div_eq_mul_inv,one_mul] at small hit
    have h : γ≤2*p := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (waiting_nonneg p hp' K), waiting_mass p hp hp' K]

/-- Markov's counting step for arbitrary dependence across the B replay totals. -/
theorem global_cutoff {Ω : Type} [Fintype Ω] (B K : ℕ) (θ : ℝ) (hK : 0<K)
    (budget : (2:ℝ)*B ≤ K*θ) (weight : Ω → ℝ) (hw : ∀ a,0≤weight a)
    (cost : Ω → Fin B → ℕ) (failed : Ω → Bool)
    (timeout : ∀ a, failed a=true → K≤∑ j,cost a j)
    (mean : ∀ j, ∑ a, weight a * (cost a j : ℝ) ≤ 2) :
    (∑ a, if failed a then weight a else 0) ≤ θ := by
  have hp : (0:ℝ)<K := by exact_mod_cast hK
  apply (le_of_mul_le_mul_left ?_ hp : _)
  calc
    (K:ℝ)*(∑ a, if failed a then weight a else 0) ≤ ∑ a, weight a * ∑ j,(cost a j:ℝ) := by
      rw [Finset.mul_sum];apply Finset.sum_le_sum;intro a _
      cases h : failed a
      · simp only [ite_false,Bool.false_eq_true,mul_zero]
        positivity [hw a]
      · simp only [ite_true]
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left _ (hw a)
        exact_mod_cast timeout a h
    _ = ∑ j, ∑ a, weight a * (cost a j:ℝ) := by simp only [Finset.mul_sum];rw [Finset.sum_comm]
    _ ≤ ∑ _j : Fin B, (2:ℝ) := Finset.sum_le_sum (fun j _ => mean j)
    _ ≤ K*θ := by simpa [mul_comm] using budget
end Foundations.SigmaReplay
