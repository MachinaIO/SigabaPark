import Definitions.Def_Foundations_TripleIdealCipherAllBudgets
import Definitions.Def_Foundations_TripleIdealCipherQueryRange

/-! Optimize the real heavy-query threshold before rounding the count of
queries. This removes an artificial query-range restriction. -/
namespace Foundations.TripleIdealCipher.Optimized
open PermutationDomains AllBudgets Cslib.Probability.PMF
private theorem balance (q k n : ℝ) (hq : 0<q) (hk : 0<k) (hn : 0<n) :
    ∃ H : ℝ, 0<H ∧ 2*H^2/n + 3*q/(H*k) = 5*q^(2/3:ℝ)/(k^(2/3:ℝ)*n^(1/3:ℝ)) := by
  let root (x : ℝ) := x^(1/3:ℝ)
  have pow3 (x : ℝ) (hx : 0≤x) : (root x)^3=x := by
    dsimp only [root];rw [← Real.rpow_mul_natCast hx];norm_num
  have pow2 (x : ℝ) (hx : 0≤x) : x^(2/3:ℝ)=(root x)^2 := by
    dsimp only [root];rw [← Real.rpow_mul_natCast hx];norm_num
  let a := root q
  let b := root k
  let c := root n
  have ha : 0<a := Real.rpow_pos_of_pos hq _
  have hb : 0<b := Real.rpow_pos_of_pos hk _
  have hc : 0<c := Real.rpow_pos_of_pos hn _
  refine ⟨a*c/b,by positivity,?_⟩
  rw [pow2 q hq.le,pow2 k hk.le]
  change 2*(a*c/b)^2/n + 3*q/(a*c/b*k) = 5*a^2/(b^2*c)
  rw [← pow3 n hn.le,← pow3 q hq.le,← pow3 k hk.le]
  change 2*(a*c/b)^2/c^3 + 3*a^3/(a*c/b*b^3)=5*a^2/(b^2*c)
  field_simp
  <;> ring

theorem bound {K X C : Type} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype X]
    [DecidableEq X] [Nonempty X] [Fintype C] (coins : PMF C) (ask : C → Ask (Option K) X)
    (q : ℕ) (test : C → List (Entry (Option K) X) → Prop) :
    let k : ℝ := Fintype.card K
    let n : ℝ := Fintype.card X
    |(∑ c, (coins c).toReal * experiment id (ask c) q (test c)) -
     (∑ c, (coins c).toReal * realGame (ask c) q (test c))| ≤
      459 * max (k/n) (Real.logb 2 n) * (q : ℝ)^2/k^3 +
      5 * (q : ℝ)^(2/3 : ℝ)/(k^(2/3 : ℝ)*n^(1/3 : ℝ)) + 6/k := by
  let k : ℝ := Fintype.card K
  let n : ℝ := Fintype.card X
  have hk : 0<k := by dsimp [k];positivity
  have hn : 0<n := by dsimp [n];positivity
  by_cases hq : q=0
  · subst q
    have h := low_query coins ask 0 test (by simp)
    dsimp only at h ⊢
    norm_num [Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] at h ⊢
    apply h.trans
    gcongr <;> norm_num
  obtain ⟨H,hH,he⟩ := balance q k n (by exact_mod_cast Nat.pos_of_ne_zero hq) hk hn
  dsimp only
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  let rhs := 459*max (k/n) (Real.logb 2 n)*(q:ℝ)^2/k^3 + 5*(q:ℝ)^(2/3:ℝ)/(k^(2/3:ℝ)*n^(1/3:ℝ)) + 6/k
  calc
    _ ≤ ∑ c, (coins c).toReal*rhs := by
      apply Finset.sum_le_sum
      intro c _
      rw [← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      apply (deterministic (ask c) q H hH (test c)).trans_eq
      change _ + 2*H^2/n + 3*q/(H*k) + 6/k = rhs
      rw [add_assoc _ (2*H^2/n) _,he]
    _ = _ := by rw [← Finset.sum_mul,sum_toReal,one_mul]

end Foundations.TripleIdealCipher.Optimized
