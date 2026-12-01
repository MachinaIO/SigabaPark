import Definitions.Def_Foundations_PermutationDomains_Comparison

open Foundations.PermutationDomains

theorem solution {U V X : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (f : U → V) (q : ℕ) :
    (∀ (ask : Ask U X) (test : List (Entry U X) → Prop),
      |experiment id ask q test - experiment f ask q test| ≤ experiment id ask q (Bad f)) ∧
    (∀ (C : Type) [Fintype C] (μ : PMF C) (ask : C → Ask U X)
      (test : C → List (Entry U X) → Prop),
      |(∑ c, (μ c).toReal * experiment id (ask c) q (test c)) -
       (∑ c, (μ c).toReal * experiment f (ask c) q (test c))| ≤
        ∑ c, (μ c).toReal * experiment id (ask c) q (Bad f)) ∧
    (∀ (ask : Ask U X) (s : Tables U X), (log ask s q).length ≤ q) := by
  refine ⟨fun a e => separate f a q e, ?_, ?_⟩
  · intro C _ μ a test
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (separate f (a c) q (test c)) ENNReal.toReal_nonneg
  · intro ask s
    induction q with
    | zero => simp [log]
    | succ q ih =>
      cases h : ask (log ask s q) <;> simp [log,h] <;> omega
