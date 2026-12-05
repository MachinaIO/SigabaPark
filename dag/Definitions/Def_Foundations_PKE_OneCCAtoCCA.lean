import Definitions.Def_Foundations_PKE
import Definitions.Def_Foundations_Impl_SchnorrID_Split
import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import Mathlib.Algebra.Order.Chebyshev

/-!
# From 1CCA to CCA security: the hybrid over the encryption queries (Theorem 12.1)

Boneh–Shoup (v0.6), Theorem 12.1 (p. 457, proof in Section 12.2): if a public-key scheme is 1CCA
secure, it is CCA secure; for an adversary `A` making at most `Q` encryption queries there are 1CCA
adversaries `B_j` (`j < Q`) with `CCAadv[A, E] ≤ Σ_j 1CCAadv[B_j, E]` (the book uses one adversary
`B` choosing `j` at random, `CCAadv = Q · 1CCAadv[B]`).

## Hybrids (law level)

`hybOracle p impl j`: the CCA challenger of Attack Game 12.1 whose `i`-th answered encryption query
(`i` = the number of earlier answers) encrypts `m₁` if `i < j` and `m₀` otherwise; decryption queries
are answered as in Attack Game 12.1. `hybExp j A` runs `A` against it.

* `hyb_zero`: Hybrid `0` is Experiment `0` of Attack Game 12.1.
* `hyb_top`: Hybrid `j` for `j ≥ A.time` is Experiment `1`: the clock bounds the number of queries
  (`Turing.MultiTapePTM.query_bounds_runOracle`), so no query has index `≥ j`
  (`runWith_congr_budget`).
* `HybLaw p impl A j B`: the 1CCA adversary `B` (Definition 12.2) has, in its Experiment `b`, the
  output law of Hybrid `j + b` (the book's `B_j`: it encrypts the first `j` queries' `m₁` and the
  later queries' `m₀` itself with `pk`, forwards query `j` to its challenger and forwards
  decryption queries, answering the ones equal to its own ciphertexts with the empty word).
* `advantage_le_sum`: `CCAadv[A] ≤ Σ_{j < A.time} 1CCAadv[B_j]` (telescoping).

## Bits (`ccaSecure_of_hybrid`)

The security notions bound `2^λ · adv² ≤ cost`. The hybrid loses a factor `Q ≤ cost A`, which is
not bounded; but an advantage is at most `1`, so only adversaries of cost `< 2^λ` matter, and
for those `Q < 2^λ`. With a 1CCA bound `1CCAadv[B]² ≤ ε(cost B)` (`ε` monotone) and wrappers of cost
`≤ F · cost A`, Cauchy–Schwarz gives `CCAadv[A]² ≤ Q² · ε(F · cost A)`, and CCA security with `λ`
bits follows from `∀ c < 2^λ, 2^λ · c² · ε(F c) ≤ c`.
-/

namespace Foundations

open SigabaNeo Cslib
open scoped ENNReal

namespace PKE

variable (p : Params) (impl : Impl sig)

/-- **Hybrid `j`'s challenger.** -/
noncomputable def hybOracle (j : ℕ) (pk sk : List Bool) :
    Fin 2 × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun q cs =>
  if q.1 = encOp then
    match encAnswer p impl (decide (cs.length < j)) pk q.2 with
    | some μ => μ.map fun c => (c, cs ++ [c])
    | none => PMF.pure ([], cs)
  else
    if q.2 ∈ cs then PMF.pure ([], cs) else
      (dec p impl sk q.2).map fun w => (encResult (decodeResult p w), cs)

/-- **Hybrid `j`.** -/
noncomputable def hybExp (j : ℕ) (A : Machine 2) : PMF (List Bool × List (List Bool)) :=
  (keyGen p impl).bind fun keys =>
    A.runWith (hybOracle p impl j keys.1 keys.2) (view p keys.1) []

/-- The 1CCA adversary `B` plays Hybrids `j` and `j + 1`. -/
def HybLaw (A : Machine 2) (j : ℕ) (B : Machine 2) : Prop :=
  ∀ b : Bool, outputsOne (ccaExp p impl true b B) =
    outputsOne (hybExp p impl (j + if b then 1 else 0) A)

theorem hybOracle_zero (pk sk : List Bool) :
    hybOracle p impl 0 pk sk = ccaOracle p impl false false pk sk := by
  funext q cs
  unfold hybOracle ccaOracle
  by_cases h : q.1 = encOp
  · have hd : decide (cs.length < 0) = false := by simp
    simp only [h, if_true, hd]
    generalize encAnswer p impl false pk q.2 = e
    cases e <;> simp
  · simp [h]

theorem hyb_zero (A : Machine 2) : hybExp p impl 0 A = ccaExp p impl false false A := by
  unfold hybExp ccaExp
  simp only [hybOracle_zero]

/-- Two oracles that agree on the states of measure below `N`, the first raising the measure by at
most one per query, run alike every program whose queries fit in the remaining budget. -/
theorem runWith_congr_budget {Q R σ α : Type} (O O' : Q → StateT σ PMF R) (m : σ → ℕ) (N : ℕ)
    (hag : ∀ q s, m s < N → O q s = O' q s)
    (hinc : ∀ q s, ∀ y ∈ (O q s).support, m y.2 ≤ m s + 1)
    {prog : Split.Prog Q R α} {n : ℕ}
    (hb : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog n) :
    ∀ s, m s + n ≤ N → ProbOracleComp.runWith O prog s = ProbOracleComp.runWith O' prog s := by
  induction hb with
  | pure a n => intro s _; simp
  | liftBind q cont n hcont ih =>
    intro s hs
    rcases q with k | q
    · have e : ∀ O : Q → StateT σ PMF R, ProbOracleComp.runWith O
          (OracleComp.query (Sum.inl k) >>= cont : Split.Prog Q R α) s =
          (ProbComp.unifOracle k).bind fun i => ProbOracleComp.runWith O (cont i) s :=
        fun O => Split.runWith_liftBind_inl O k cont s
      rw [e, e]
      simp only [Sum.elim_inl, add_zero] at hs
      exact congrArg _ (funext fun i => ih i s hs)
    · have e : ∀ O : Q → StateT σ PMF R, ProbOracleComp.runWith O
          (OracleComp.query (Sum.inr q) >>= cont : Split.Prog Q R α) s =
          (O q s).bind fun rs => ProbOracleComp.runWith O (cont rs.1) rs.2 :=
        fun O => Split.runWith_liftBind_inr O q cont s
      simp only [Sum.elim_inr] at hs
      rw [e, e, ← hag q s (by omega)]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
      exact ih y.1 y.2 (by have := hinc q s y hy; omega)

theorem hybOracle_inc (j : ℕ) (pk sk : List Bool) (q : Fin 2 × List Bool) (cs : List (List Bool)) :
    ∀ y ∈ (hybOracle p impl j pk sk q cs).support, y.2.length ≤ cs.length + 1 := by
  intro y hy
  unfold hybOracle at hy
  split_ifs at hy
  · split at hy
    · rw [PMF.support_map] at hy
      obtain ⟨c, -, rfl⟩ := hy
      simp
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hy; rw [hy]; simp
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hy; rw [hy]; simp
  · rw [PMF.support_map] at hy
    obtain ⟨c, -, rfl⟩ := hy
    simp

theorem hybOracle_top (j : ℕ) (pk sk : List Bool) (q : Fin 2 × List Bool)
    (cs : List (List Bool)) (h : cs.length < j) :
    hybOracle p impl j pk sk q cs = ccaOracle p impl false true pk sk q cs := by
  unfold hybOracle ccaOracle
  by_cases h' : q.1 = encOp
  · simp only [h', if_true, h, decide_true]
    generalize encAnswer p impl _ pk q.2 = e
    cases e <;> simp
  · simp [h']

/-- **Hybrid `j ≥ A.time` is Experiment `1`.** -/
theorem hyb_top (A : Machine 2) {j : ℕ} (hj : A.time ≤ j) :
    hybExp p impl j A = ccaExp p impl false true A := by
  unfold hybExp ccaExp
  refine congrArg _ (funext fun keys => ?_)
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time (view p keys.1)).1
  have hb' : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (A.machine.runOracle A.time (view p keys.1)) A.time :=
    hb.of_le fun q => by rcases q with _ | _ <;> simp
  exact runWith_congr_budget _ _ List.length j
    (fun q cs h => hybOracle_top p impl j keys.1 keys.2 q cs h)
    (fun q cs => hybOracle_inc p impl j keys.1 keys.2 q cs) hb' [] (by simpa using hj)

/-- **Theorem 12.1, law level**: `CCAadv[A] ≤ Σ_{j < A.time} 1CCAadv[B_j]`. -/
theorem advantage_le_sum (A : Machine 2) (B : ℕ → Machine 2)
    (hB : ∀ j < A.time, HybLaw p impl A j (B j)) :
    |outputsOne (ccaExp p impl false false A) - outputsOne (ccaExp p impl false true A)| ≤
      ∑ j ∈ Finset.range A.time, |outputsOne (ccaExp p impl true false (B j)) -
        outputsOne (ccaExp p impl true true (B j))| := by
  rw [← hyb_zero, ← hyb_top p impl A le_rfl]
  have tel : outputsOne (hybExp p impl 0 A) - outputsOne (hybExp p impl A.time A) =
      ∑ j ∈ Finset.range A.time,
        (outputsOne (hybExp p impl j A) - outputsOne (hybExp p impl (j + 1) A)) := by
    rw [Finset.sum_range_sub']
  rw [tel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have h := hB j (Finset.mem_range.mp hj)
  rw [h false, h true]
  simp

theorem outer_le_one' {X : Type} (r : PMF X) (S : Set X) : r.toOuterMeasure S ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  calc ∑' x, S.indicator r x ≤ ∑' x, r x :=
        ENNReal.summable.tsum_le_tsum (fun x => by by_cases h : x ∈ S <;> simp [h]) ENNReal.summable
    _ = 1 := r.tsum_coe

theorem outputsOne_mem' {σ : Type} (r : PMF (List Bool × σ)) :
    0 ≤ outputsOne r ∧ outputsOne r ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have := ENNReal.toReal_mono ENNReal.one_ne_top (outer_le_one' r {x | x.1 = [true]})
  simpa [outputsOne, prob] using this

/-- **Theorem 12.1 with bits.** -/
theorem ccaSecure_of_hybrid (ε : ℕ → ℝ) (hmono : Monotone ε) (F : ℕ)
    (h1 : ∀ B : Machine 2, (outputsOne (ccaExp p impl true false B) -
      outputsOne (ccaExp p impl true true B)) ^ 2 ≤ ε B.cost)
    (hred : ∀ A : Machine 2, ∀ j < A.time, ∃ B : Machine 2, HybLaw p impl A j B ∧
      B.cost ≤ F * A.cost)
    (hpar : ∀ c : ℕ, (c : ℝ) < 2 ^ p.secBits → 2 ^ p.secBits * ((c : ℝ) ^ 2 * ε (F * c)) ≤ c) :
    CCASecure p impl := by
  intro A
  unfold IndistBits
  have m0 := outputsOne_mem' (ccaExp p impl false false A)
  have m1 := outputsOne_mem' (ccaExp p impl false true A)
  set x := outputsOne (ccaExp p impl false false A) - outputsOne (ccaExp p impl false true A)
  have hx1 : x ^ 2 ≤ 1 := by
    have : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg x, sq_abs x]
  by_cases hbig : (2 : ℝ) ^ p.secBits ≤ A.cost
  · nlinarith [sq_nonneg x]
  push Not at hbig
  have hred' : ∀ j, ∃ B : Machine 2, j < A.time → HybLaw p impl A j B ∧ B.cost ≤ F * A.cost := by
    intro j
    by_cases hj : j < A.time
    · obtain ⟨B, hB, hBc⟩ := hred A j hj
      exact ⟨B, fun _ => ⟨hB, hBc⟩⟩
    · exact ⟨A, fun h => absurd h hj⟩
  choose B hBB using hred'
  have hB : ∀ j < A.time, HybLaw p impl A j (B j) := fun j hj => (hBB j hj).1
  have hBc : ∀ j < A.time, (B j).cost ≤ F * A.cost := fun j hj => (hBB j hj).2
  have hle := advantage_le_sum p impl A B hB
  set y : ℕ → ℝ := fun j => |outputsOne (ccaExp p impl true false (B j)) -
    outputsOne (ccaExp p impl true true (B j))|
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range A.time) (f := y)
  have hy : ∀ j ∈ Finset.range A.time, y j ^ 2 ≤ ε (F * A.cost) := by
    intro j hj
    simp only [y, sq_abs]
    exact (h1 (B j)).trans (hmono (hBc j (Finset.mem_range.mp hj)))
  have hsum : ∑ j ∈ Finset.range A.time, y j ^ 2 ≤ A.time * ε (F * A.cost) := by
    have := Finset.sum_le_sum hy
    simpa using this
  have hT : (A.time : ℝ) ≤ A.cost := by exact_mod_cast (show A.time ≤ A.cost by unfold Machine.cost; omega)
  have hx2 : x ^ 2 ≤ (∑ j ∈ Finset.range A.time, y j) ^ 2 := by
    have h0 : 0 ≤ ∑ j ∈ Finset.range A.time, y j := Finset.sum_nonneg fun j _ => abs_nonneg _
    nlinarith [abs_nonneg x, sq_abs x]
  have hε : 0 ≤ ε (F * A.cost) ∨ A.time = 0 := by
    by_cases h0 : A.time = 0
    · exact Or.inr h0
    · left
      have := (sq_nonneg _).trans (h1 (B 0))
      exact this.trans (hmono (hBc 0 (by omega)))
  have hp := hpar A.cost hbig
  have h2 : (0 : ℝ) < 2 ^ p.secBits := by positivity
  rcases hε with hε | h0
  · have key : x ^ 2 ≤ (A.cost : ℝ) ^ 2 * ε (F * A.cost) := by
      calc x ^ 2 ≤ (∑ j ∈ Finset.range A.time, y j) ^ 2 := hx2
        _ ≤ A.time * (A.time * ε (F * A.cost)) := by
            simp only [Finset.card_range] at hcs; nlinarith [Nat.cast_nonneg (α := ℝ) A.time]
        _ ≤ (A.cost : ℝ) ^ 2 * ε (F * A.cost) := by
            have := mul_le_mul hT hT (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            nlinarith [Nat.cast_nonneg (α := ℝ) A.time]
    calc (2 : ℝ) ^ p.secBits * x ^ 2 ≤ 2 ^ p.secBits * ((A.cost : ℝ) ^ 2 * ε (F * A.cost)) :=
          mul_le_mul_of_nonneg_left key h2.le
      _ ≤ A.cost := hp
  · have : ∑ j ∈ Finset.range A.time, y j = 0 := by rw [h0]; simp
    rw [this] at hx2
    have hx0 : x ^ 2 ≤ 0 := by simpa using hx2
    nlinarith [Nat.cast_nonneg (α := ℝ) A.cost]

end PKE

end Foundations
