import Definitions.Def_Foundations_Impl_SchnorrID_Split
import Definitions.Def_Foundations_NumberKit
import CslibFrontier.Languages.Probabilistic.QueryCount

/-!
# Hybrids over the queries of an oracle run, and shifted fair coins

Support for Boneh–Shoup (v0.6), Theorem 19.3 (p. 761): replacing the answers of one channel of a
challenger by answers that are close in expectation, query by query, changes the expectation of
every `[0, 1]`-valued function of the run's end by at most (number of such queries) × (closeness).

* `exp_le_hybrid`: for two challengers `O₁`, `O₂` that agree on the queries of cost `0` and, on the
  others, satisfy `E_{O₁}[f] ≤ E_{O₂}[f] + δ` for every `f ≤ 1`, a program making queries of total
  cost at most `n` (`OracleComp.IsCostBounded`, the machine clock bounds it:
  `Turing.MultiTapePTM.query_bounds_runOracle`) has `E_{O₁}[W] ≤ E_{O₂}[W] + n δ`.
* `sum_shift_le`, `exp_shift_le`: shifting `t` fair coins read as a number by `s` changes the
  expectation of a `[0, 1]`-valued function by at most `s / 2^t` (the expectation version of
  `Schnorr.shift_close`).
-/

namespace Foundations
namespace Split

open Cslib NumberKit
open scoped ENNReal

variable {Q R σ α : Type}

theorem tsum_mul_le_one {β : Type} (μ : PMF β) (f : β → ℝ≥0∞) (hf : ∀ x, f x ≤ 1) :
    ∑' x, μ x * f x ≤ 1 :=
  (ENNReal.tsum_le_tsum fun x => mul_le_of_le_one_right' (hf x)).trans_eq μ.tsum_coe

theorem tsum_mul_add_const {β : Type} (μ : PMF β) (f : β → ℝ≥0∞) (c : ℝ≥0∞) :
    ∑' x, μ x * (f x + c) = ∑' x, μ x * f x + c := by
  simp only [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

/-- **The hybrid argument over the queries of a run.** -/
theorem exp_le_hybrid (O₁ O₂ : Q → StateT σ PMF R) (cost : Q → ℕ) (δ : ℝ≥0∞)
    (hsame : ∀ q s, cost q = 0 → O₁ q s = O₂ q s)
    (hclose : ∀ q s (f : R × σ → ℝ≥0∞), (∀ x, f x ≤ 1) →
      ∑' x, O₁ q s x * f x ≤ ∑' x, O₂ q s x * f x + δ)
    (W : α × σ → ℝ≥0∞) (hW : ∀ x, W x ≤ 1) {prog : Prog Q R α} {n : ℕ}
    (hb : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) prog n) (s : σ) :
    ∑' x, ProbOracleComp.runWith O₁ prog s x * W x ≤
      ∑' x, ProbOracleComp.runWith O₂ prog s x * W x + n * δ := by
  induction hb generalizing s with
  | pure a n =>
    rw [ProbOracleComp.runWith_pure]
    exact le_self_add
  | liftBind q cont n hcont ih =>
    rcases q with m | q
    · have e : ∀ O : Q → StateT σ PMF R, ProbOracleComp.runWith O
          (OracleComp.query (Sum.inl m) >>= cont : Prog Q R α) s =
          (ProbComp.unifOracle m).bind fun i => ProbOracleComp.runWith O (cont i) s :=
        fun O => runWith_liftBind_inl O m cont s
      rw [e, e, tsum_bind_mul, tsum_bind_mul]
      simp only [Sum.elim_inl, add_zero]
      calc ∑' i, ProbComp.unifOracle m i * ∑' x, ProbOracleComp.runWith O₁ (cont i) s x * W x
          ≤ ∑' i, ProbComp.unifOracle m i *
              (∑' x, ProbOracleComp.runWith O₂ (cont i) s x * W x + n * δ) :=
            ENNReal.tsum_le_tsum fun i => by gcongr; exact ih i s
        _ = _ := tsum_mul_add_const _ _ _
    · have e : ∀ O : Q → StateT σ PMF R, ProbOracleComp.runWith O
          (OracleComp.query (Sum.inr q) >>= cont : Prog Q R α) s =
          (O q s).bind fun rs => ProbOracleComp.runWith O (cont rs.1) rs.2 :=
        fun O => runWith_liftBind_inr O q cont s
      rw [e, e, tsum_bind_mul, tsum_bind_mul]
      simp only [Sum.elim_inr]
      set F₂ : R × σ → ℝ≥0∞ := fun rs => ∑' x, ProbOracleComp.runWith O₂ (cont rs.1) rs.2 x * W x
      have hF₂ : ∀ rs, F₂ rs ≤ 1 := fun rs => tsum_mul_le_one _ _ hW
      have h1 : ∑' rs, O₁ q s rs * ∑' x, ProbOracleComp.runWith O₁ (cont rs.1) rs.2 x * W x ≤
          ∑' rs, O₁ q s rs * F₂ rs + n * δ := by
        rw [← tsum_mul_add_const]
        exact ENNReal.tsum_le_tsum fun rs => by gcongr; exact ih rs.1 rs.2
      refine h1.trans ?_
      by_cases hc : cost q = 0
      · rw [hsame q s hc, hc, add_zero]
      · calc ∑' rs, O₁ q s rs * F₂ rs + n * δ ≤ ∑' rs, O₂ q s rs * F₂ rs + δ + n * δ := by
              gcongr; exact hclose q s F₂ hF₂
          _ ≤ ∑' rs, O₂ q s rs * F₂ rs + (n + cost q : ℕ) * δ := by
              rw [add_assoc]
              gcongr
              have : (1 : ℝ≥0∞) ≤ cost q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
              calc δ + n * δ = (n + 1) * δ := by ring
                _ ≤ (n + cost q : ℕ) * δ := by push_cast; gcongr

/-! ### Shifted coins -/

/-- Shifting the argument of a `[0, 1]`-valued sequence by `s` raises its sum over `[0, N)` by at
most `s`. -/
theorem sum_shift_le (f : ℕ → ℝ≥0∞) (hf : ∀ m, f m ≤ 1) (N s : ℕ) :
    ∑ r ∈ Finset.range N, f (r + s) ≤ ∑ r ∈ Finset.range N, f r + s := by
  have h1 := Finset.sum_range_add f s N
  have e : ∑ x ∈ Finset.range N, f (s + x) = ∑ r ∈ Finset.range N, f (r + s) :=
    Finset.sum_congr rfl fun x _ => by rw [add_comm]
  rw [e] at h1
  have h2 := Finset.sum_range_add f N s
  rw [add_comm s N] at h1
  have b2 : ∑ x ∈ Finset.range s, f (N + x) ≤ s := by
    calc ∑ x ∈ Finset.range s, f (N + x) ≤ ∑ _x ∈ Finset.range s, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun x _ => hf _
      _ = s := by simp
  calc ∑ r ∈ Finset.range N, f (r + s)
      ≤ ∑ x ∈ Finset.range s, f x + ∑ r ∈ Finset.range N, f (r + s) := le_add_self
    _ = ∑ x ∈ Finset.range (N + s), f x := h1.symm
    _ = ∑ x ∈ Finset.range N, f x + ∑ x ∈ Finset.range s, f (N + x) := h2
    _ ≤ _ := by gcongr

/-- **Shifting `t` fair coins by `s` moves expectations of `[0, 1]`-valued functions by at most
`s / 2^t`.** -/
theorem exp_shift_le (t s : ℕ) (f : ℕ → ℝ≥0∞) (hf : ∀ m, f m ≤ 1) :
    ∑' r, (Probability.PMF.uniformOfFintype (Fin (2 ^ t))) r * f (r.val + s) ≤
      ∑' r, (Probability.PMF.uniformOfFintype (Fin (2 ^ t))) r * f r.val + (s : ℝ≥0∞) / 2 ^ t := by
  simp only [tsum_fintype, Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun r => f (r + s)) (2 ^ t),
    Fin.sum_univ_eq_sum_range (fun r => f r) (2 ^ t)]
  have hN : (((2 ^ t : ℕ)) : ℝ≥0∞) = 2 ^ t := by push_cast; rfl
  rw [hN]
  calc (2 ^ t : ℝ≥0∞)⁻¹ * ∑ r ∈ Finset.range (2 ^ t), f (r + s)
      ≤ (2 ^ t : ℝ≥0∞)⁻¹ * (∑ r ∈ Finset.range (2 ^ t), f r + s) := by
        gcongr; exact sum_shift_le f hf _ s
    _ = _ := by rw [mul_add, ENNReal.div_eq_inv_mul]

end Split
end Foundations
