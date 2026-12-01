import Definitions.Def_Foundations_TripleIdealCipherExposure

/-! The full adaptive real versus ideal 3E experiment in the range q⁷ n ≤ k⁷.
The key exposure coupling already implies the fractional-power term in this range. -/
namespace Foundations.TripleIdealCipher
open PermutationDomains

private theorem fractional (q k n : ℝ) (hq : 0 ≤ q) (hk : 0 < k) (hn : 0 < n)
    (hr : q^7*n ≤ k^7) :
    q^3/k^3 ≤ q^(2/3:ℝ)/(k^(2/3:ℝ)*n^(1/3:ℝ)) := by
  have root2 (x : ℝ) (hx : 0 ≤ x) : (x^(2/3:ℝ))^3 = x^2 := by
    rw [← Real.rpow_mul_natCast hx]; norm_num
  have root1 : (n^(1/3:ℝ))^3 = n := by
    rw [← Real.rpow_mul_natCast hn.le]; norm_num
  apply le_of_not_gt
  intro bad
  have cube := pow_lt_pow_left₀ bad (show 0 ≤ q^(2/3:ℝ)/(k^(2/3:ℝ)*n^(1/3:ℝ)) by positivity) (by decide : (3:ℕ) ≠ 0)
  rw [div_pow,div_pow,mul_pow,root2 q hq,root2 k hk.le,root1] at cube
  have cross := (div_lt_div_iff₀ (by positivity) (by positivity)).mp cube
  have contra := mul_le_mul_of_nonneg_left hr (show 0 ≤ q^2*k^2 by positivity)
  nlinarith only [cross,contra]

theorem low_query {K X C : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype C] (coins : PMF C)
    (ask : C → Ask (Option K) X) (q : ℕ) (test : C → List (Entry (Option K) X) → Prop)
    (range : q^7*Fintype.card X ≤ (Fintype.card K)^7) :
    let k : ℝ := Fintype.card K
    let n : ℝ := Fintype.card X
    |(∑ c, (coins c).toReal * experiment id (ask c) q (test c)) -
      (∑ c, (coins c).toReal * realGame (ask c) q (test c))| ≤
      (q:ℝ)^(2/3:ℝ)/(k^(2/3:ℝ)*n^(1/3:ℝ)) + 3/k := by
  let k : ℝ := Fintype.card K
  let n : ℝ := Fintype.card X
  have hk : 0 < k := by dsimp [k]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have hb := fractional q k n (Nat.cast_nonneg q) hk hn (by dsimp [k,n]; exact_mod_cast range)
  apply (exposure coins ask q test).trans
  calc
    _ = (q:ℝ)^3/k^3 + 3/k := by change (_ + 3*k^2)/k^3 = _;field_simp
    _ ≤ _ := add_le_add hb le_rfl

end Foundations.TripleIdealCipher
