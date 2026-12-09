import Definitions.Def_Foundations_ThresholdGapRosterWorstCase

/-! Adaptive exact-roster tests have the same barrier as advance lists.
Fixing private randomness fixes the entire path before the first match.
This includes randomized adaptive stopping rules and repeated queries. -/
namespace Foundations.ThresholdGapAdaptivePrediction
open Cslib.Probability.PMF ThresholdGapRosterPrediction
open scoped ENNReal
inductive Policy (n : ℕ) : ℕ → Type where
  | stop {Q} : Policy n Q
  | test {Q} (guess : Roster n) (next : Bool → Policy n Q) : Policy n (Q+1)

def guesses {n Q : ℕ} : Policy n Q → Finset (Roster n)
  | .stop => ∅
  | .test x next => insert x (guesses (next false))
def success {n Q : ℕ} (roster : Roster n) : Policy n Q → Bool
  | .stop => false
  | .test x next => let bit := decide (roster=x); bit || success roster (next bit)

theorem path {n Q : ℕ} (r : Roster n) (p : Policy n Q) : success r p=decide (r∈guesses p) := by
  induction p with
  | stop => simp [success,guesses]
  | test x next ih =>
    by_cases h : r=x <;> simp [success,guesses,h,ih]

theorem capacity {n Q : ℕ} (p : Policy n Q) : (guesses p).card≤Q := by
  induction p with
  | stop => simp [guesses]
  | test x next ih =>
    exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ (ih false))

noncomputable def game {n Q : ℕ} (r : Roster n) (alg : PMF (Policy n Q)) :=
  alg.map (success r)

theorem lower {n : ℕ} [NeZero n] (Q : ℕ) (alg : PMF (Policy n Q)) (p : ℝ≥0∞)
    (guarantee : ∀ r, p≤game r alg true) :
    p*((2^n-1:ℕ):ℝ≥0∞)≤Q := by
  apply ThresholdGapRosterWorstCase.necessary Q (alg.map guesses) _ p
  · intro r
    have eq : success r=fun a : Policy n Q => decide (r∈guesses a) := funext (path r)
    simpa only [ThresholdGapRosterWorstCase.against,PMF.map_comp,Function.comp_def,game,eq] using guarantee r
  · intro s hs
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
    exact capacity a

theorem no_polynomial (C e : ℕ) : ∃ n,∀ alg : PMF (Policy n (C*(n+1)^e)),
    ∃ roster,game roster alg true<1/2 := by
  obtain ⟨n,hn⟩ := ThresholdGapRosterBarrier.barrier (2*C) e
  have count := ThresholdGapRosterLoss.full_threshold_count n
  have ne : n≠0 := by rintro rfl;simp at count;omega
  letI : NeZero n := ⟨ne⟩
  refine ⟨n,fun alg => ?_⟩
  by_contra! all
  have h := lower (C*(n+1)^e) alg (1/2) all
  have bound : ((2^n-1:ℕ):ℝ≥0∞)≤(2:ℝ≥0∞)*(C*(n+1)^e:ℕ) := by
    calc _ = 2*((1/2:ℝ≥0∞)*((2^n-1:ℕ):ℝ≥0∞)) := by rw [←mul_assoc,one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
         _ ≤ _ := by gcongr
  have hb : 2^n-1≤2*(C*(n+1)^e) := by exact_mod_cast bound
  rw [Nat.mul_assoc] at hn
  omega
end Foundations.ThresholdGapAdaptivePrediction
