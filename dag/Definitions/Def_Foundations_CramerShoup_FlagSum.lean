import Definitions.Def_Foundations_CramerShoup_Bound
import Definitions.Def_Foundations_Impl_SchnorrID_Split

/-!
# Flags raised by a hidden parameter: a union bound over the queries of an oracle run

Support for the information-theoretic steps of Boneh–Shoup (v0.6), Theorem 12.9 (Lemma 12.8,
(12.27), p. 492): an oracle family `O x` indexed by a hidden parameter `x` (weighted by `w`) whose
**answers do not depend on `x`** (`A`), and which only raises a flag on the queries with
`bad x q s`. If, for every query and state, the weight of the parameters that raise the flag is at
most `δ`, then a program making at most `n` queries raises the flag with total weight at most
`n · δ` (`flag_sum_le`): the answers carry no information about `x`, so each query is a fresh guess.

This is the union bound "`Pr[Z₅] ≤ Q_d / q`" of the book with the adversary's view made explicit:
the parameter `x` is the part of the secret key that the view does not determine.
-/

namespace Foundations

open SigabaNeo Cslib
open scoped ENNReal

namespace CSKit

variable {Q R σ α X : Type}

/-- The probability of a raised flag as a sum. -/
theorem outer_flagged_pure (a : α) (s : σ) (f : Bool) :
    (PMF.pure (a, (s, f))).toOuterMeasure (flagged : Set (α × (σ × Bool))) =
      if f then 1 else 0 := by
  rw [PMF.toOuterMeasure_pure_apply]
  cases f <;> simp [flagged]

theorem ite_or_le (a b : Bool) :
    ((if (a || b) then 1 else 0 : ℝ≥0∞)) ≤ (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> simp

/-- **The flag union bound.** -/
theorem flag_sum_le (w : X → ℝ≥0∞) (A : Q → StateT σ PMF R) (bad : X → Q → σ → Bool)
    (O : X → Q → StateT (σ × Bool) PMF R)
    (hO : ∀ x, w x ≠ 0 → ∀ q s b,
      O x q (s, b) = (A q s).map fun y => (y.1, (y.2, b || bad x q s)))
    (δ : ℝ≥0∞) (hδ : ∀ q s, ∑' x, w x * (if bad x q s then 1 else 0) ≤ δ)
    {prog : Split.Prog Q R α} {n : ℕ}
    (hb : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog n) :
    ∀ (s : σ) (f : X → Bool),
      ∑' x, w x * (ProbOracleComp.runWith (O x) prog (s, f x)).toOuterMeasure flagged ≤
        ∑' x, w x * (if f x then 1 else 0) + n * δ := by
  induction hb with
  | pure a n =>
    intro s f
    simp only [ProbOracleComp.runWith_pure, outer_flagged_pure]
    exact le_self_add
  | liftBind q cont n hcont ih =>
    intro s f
    rcases q with m | q
    · have e : ∀ x, ProbOracleComp.runWith (O x)
          (OracleComp.query (Sum.inl m) >>= cont : Split.Prog Q R α) (s, f x) =
          (ProbComp.unifOracle m).bind fun i => ProbOracleComp.runWith (O x) (cont i) (s, f x) :=
        fun x => Split.runWith_liftBind_inl (O x) m cont (s, f x)
      simp only [e, PMF.toOuterMeasure_bind_apply, Sum.elim_inl, add_zero]
      calc ∑' x, w x * ∑' i, ProbComp.unifOracle m i *
              (ProbOracleComp.runWith (O x) (cont i) (s, f x)).toOuterMeasure flagged
          = ∑' i, ProbComp.unifOracle m i * ∑' x, w x *
              (ProbOracleComp.runWith (O x) (cont i) (s, f x)).toOuterMeasure flagged := by
            simp only [← ENNReal.tsum_mul_left]
            rw [ENNReal.tsum_comm]
            refine tsum_congr fun i => tsum_congr fun x => ?_
            ring
        _ ≤ ∑' i, ProbComp.unifOracle m i *
              (∑' x, w x * (if f x then 1 else 0) + n * δ) :=
            ENNReal.tsum_le_tsum fun i => by gcongr; exact ih i s f
        _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · have e : ∀ x, w x ≠ 0 → ProbOracleComp.runWith (O x)
          (OracleComp.query (Sum.inr q) >>= cont : Split.Prog Q R α) (s, f x) =
          (A q s).bind fun y => ProbOracleComp.runWith (O x) (cont y.1) (y.2, f x || bad x q s) := by
        intro x hx
        have e0 : ProbOracleComp.runWith (O x)
            (OracleComp.query (Sum.inr q) >>= cont : Split.Prog Q R α) (s, f x) =
            (O x q (s, f x)).bind fun rs => ProbOracleComp.runWith (O x) (cont rs.1) rs.2 :=
          Split.runWith_liftBind_inr (O x) q cont (s, f x)
        rw [e0, hO x hx q s (f x), PMF.bind_map]
        rfl
      have e2 : ∀ x, w x * (ProbOracleComp.runWith (O x)
          (OracleComp.query (Sum.inr q) >>= cont : Split.Prog Q R α) (s, f x)).toOuterMeasure
            flagged = ∑' y, A q s y * (w x * (ProbOracleComp.runWith (O x) (cont y.1)
              (y.2, f x || bad x q s)).toOuterMeasure flagged) := by
        intro x
        by_cases hx : w x = 0
        · simp [hx]
        · rw [e x hx, PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun y => ?_
          ring
      simp only [e2, Sum.elim_inr]
      rw [ENNReal.tsum_comm]
      calc ∑' y, ∑' x, A q s y * (w x * (ProbOracleComp.runWith (O x) (cont y.1)
              (y.2, f x || bad x q s)).toOuterMeasure flagged)
          = ∑' y, A q s y * ∑' x, w x * (ProbOracleComp.runWith (O x) (cont y.1)
              (y.2, f x || bad x q s)).toOuterMeasure flagged := by
            simp only [ENNReal.tsum_mul_left]
        _ ≤ ∑' y, A q s y * (∑' x, w x * (if (f x || bad x q s) then 1 else 0) + n * δ) :=
            ENNReal.tsum_le_tsum fun y => by
              gcongr; exact ih y.1 y.2 fun x => f x || bad x q s
        _ = ∑' x, w x * (if (f x || bad x q s) then 1 else 0) + n * δ := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ ≤ (∑' x, w x * (if f x then 1 else 0) + ∑' x, w x * (if bad x q s then 1 else 0)) +
              n * δ := by
            gcongr
            rw [← ENNReal.tsum_add]
            refine ENNReal.tsum_le_tsum fun x => ?_
            rw [← mul_add]
            exact mul_le_mul' le_rfl (ite_or_le _ _)
        _ ≤ ∑' x, w x * (if f x then 1 else 0) + ((n + 1 : ℕ) : ℝ≥0∞) * δ := by
            rw [add_assoc]
            gcongr
            calc ∑' x, w x * (if bad x q s then 1 else 0) + n * δ ≤ δ + n * δ := by
                  gcongr; exact hδ q s
              _ = ((n + 1 : ℕ) : ℝ≥0∞) * δ := by push_cast; ring

end CSKit

end Foundations
