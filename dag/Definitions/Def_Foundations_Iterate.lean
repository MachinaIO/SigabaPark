import Definitions.Def_Foundations_Compose

/-!
# Bounded iteration of a carried sub-machine call

Merkle–Damgård (and every construction that calls a sub-implementation's machine a number of times
that depends on the input) needs a loop around `Foundations.Carry.onFirst`. This file provides the
**unrolled** loop: for a bound `K`,

  `iterate M R Q n K = (onFirst M n ; R) ; (onFirst M n ; R) ; … ; Q`   (`K` rounds, then `Q`),

all compositions being `Machine.andThenLin`. One round on the word `frame u ++ rest` (at most `n`
long) runs `M` on `u`, keeps `rest` aside, and then the step machine `R` (typically a tape program,
`XProg.toMachineT`) reads `frame w ++ rest`, `w ← M(u)`, and writes the input of the next round.

**A variable number of calls (at most `K`).** A round whose call is not needed can still run `M`:
the step `R` simply ignores `w` (e.g. `R` keeps a counter or a flag in `rest`, and on a finished
state writes `frame u₀ ++ rest` again for a dummy `u₀`). Since `PMF.bind μ (fun _ => ν) = ν`, the law
is unaffected (`run_iterate_succ_const`), whatever `M` does on `u₀`.

## Main results

* `run_iterate_zero`, **`run_iterate_succ`**: the law of one more round;
  `run_iterate_succ_const`: a round whose step ignores the output of `M`;
* **`run_iterate_of`**: with a round kernel `step` and an invariant `Inv` (every word satisfying
  `Inv` is `frame u ++ rest`, at most `n` long, and one round is `step`; `step` keeps `Inv`), the law
  of `iterate M R Q n K` on `x` with `Inv x` is `K` steps of the kernel (`kpow step K x`), then `Q`;
* `deterministic_iterate`;
* **`time_iterate_le`**: the clock is linear in `K`:
  `time ≤ K · (143 · M.time + 44 n + 11 · R.time + 185) + Q.time`;
* **`cost_iterate_le`**: `cost ≤ iterFactor M R n ^ K * Q.cost`, with
  `iterFactor M R n = 250000000000 · onFirstFactor n · R.cost · M.cost`.

**Why the cost is a power of `K`.** The description length of a `Machine` is
`6 · states · 3^tapes · (…)`, and `andThenLin` adds the work tapes of its two stages; the `K`
unrolled copies of `M` therefore have `≥ K · M.tapes` tapes in all, and the description length is
at least `(3^M.tapes)^K`. A bound `K · factor · M.cost + …` (as the clock has, `time_iterate_le`)
needs a single copy of `M` re-entered `K` times, i.e. a loop at the level of `MultiTapePTM`
(re-reading the sub-input from a work tape instead of the input tape); that machine is not built
here. For a fixed `K` (as in Merkle–Damgård, `K ≤ numBlocks L`) the unrolled bound is still an
explicit polynomial of degree `K` in `M.cost`.
-/

namespace Foundations.Iterate

open SigabaNeo Cslib Turing

/-- **`K` rounds, then `Q`**: each round runs `M` on the first frame (with the rest carried along,
inputs at most `n` long) and then the step machine `R`. -/
noncomputable def iterate (M R Q : Machine) (n : ℕ) : ℕ → Machine
  | 0 => Q
  | K + 1 => (Carry.onFirst M n).andThenLin (R.andThenLin (iterate M R Q n K))

variable (M R Q : Machine) (n : ℕ)

theorem iterate_zero : iterate M R Q n 0 = Q := rfl

theorem iterate_succ (K : ℕ) :
    iterate M R Q n (K + 1) = (Carry.onFirst M n).andThenLin (R.andThenLin (iterate M R Q n K)) :=
  rfl

theorem run_iterate_zero (x : List Bool) : (iterate M R Q n 0).run x = Q.run x := rfl

/-- **One more round**: on `frame u ++ rest` (at most `n` long), run `M` on `u`, then `R` on
`frame w ++ rest`, then the remaining rounds. -/
theorem run_iterate_succ (K : ℕ) (u rest : List Bool)
    (hn : (MultiTapeTM.frame u ++ rest).length ≤ n) :
    (iterate M R Q n (K + 1)).run (MultiTapeTM.frame u ++ rest) =
      (M.run u).bind fun w =>
        (R.run (MultiTapeTM.frame w ++ rest)).bind (iterate M R Q n K).run := by
  rw [iterate_succ, Machine.run_andThenLin, Carry.run_onFirst M n u rest hn, PMF.bind_map]
  congr 1
  funext w
  rw [Function.comp_apply, Machine.run_andThenLin]

/-- **A round whose step ignores the output of `M`** (a dummy call): its law is that of `R` on any
output, whatever the law of `M` on `u`. -/
theorem run_iterate_succ_const (K : ℕ) (u rest y : List Bool)
    (hn : (MultiTapeTM.frame u ++ rest).length ≤ n)
    (hR : ∀ w, R.run (MultiTapeTM.frame w ++ rest) = PMF.pure y) :
    (iterate M R Q n (K + 1)).run (MultiTapeTM.frame u ++ rest) = (iterate M R Q n K).run y := by
  rw [run_iterate_succ M R Q n K u rest hn]
  simp only [hR, PMF.pure_bind]
  exact PMF.bind_const _ _

/-! ### The law by an invariant -/

/-- `K` steps of a kernel, the first step first. -/
noncomputable def kpow (step : List Bool → PMF (List Bool)) : ℕ → List Bool → PMF (List Bool)
  | 0 => PMF.pure
  | K + 1 => fun x => (step x).bind (kpow step K)

/-- **The law of the loop by an invariant**: if every word `x` with `Inv x` is `frame u ++ rest`
(at most `n` long) on which one round has the law `step x`, and `step` keeps `Inv`, then `K` rounds
and `Q` on such an `x` are `K` steps of the kernel and then `Q`. -/
theorem run_iterate_of (step : List Bool → PMF (List Bool)) (Inv : List Bool → Prop)
    (hround : ∀ x, Inv x → ∃ u rest, x = MultiTapeTM.frame u ++ rest ∧ x.length ≤ n ∧
      ((M.run u).bind fun w => R.run (MultiTapeTM.frame w ++ rest)) = step x)
    (hinv : ∀ x, Inv x → ∀ y ∈ (step x).support, Inv y) :
    ∀ (K : ℕ) (x : List Bool), Inv x →
      (iterate M R Q n K).run x = (kpow step K x).bind Q.run
  | 0, x, _ => by rw [run_iterate_zero, kpow, PMF.pure_bind]
  | K + 1, x, hx => by
    obtain ⟨u, rest, rfl, hn, hs⟩ := hround x hx
    rw [run_iterate_succ M R Q n K u rest hn]
    show _ = ((step _).bind (kpow step K)).bind Q.run
    rw [← hs, PMF.bind_bind, PMF.bind_bind]
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    apply Probability.PMF.bind_congr_on_support
    intro y hy
    have hyS : y ∈ (step (MultiTapeTM.frame u ++ rest)).support := by
      rw [← hs, PMF.mem_support_bind_iff]; exact ⟨w, hw, hy⟩
    exact run_iterate_of step Inv hround hinv K y (hinv _ hx y hyS)

/-! ### Determinism and cost -/

theorem deterministic_iterate (hM : M.Deterministic) (hR : R.Deterministic)
    (hQ : Q.Deterministic) : ∀ K, (iterate M R Q n K).Deterministic
  | 0 => hQ
  | K + 1 => Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst M hM n)
      (Carry.deterministic_andThenLin _ _ hR (deterministic_iterate hM hR hQ K))

/-- **The clock is linear in the number of rounds.** -/
theorem time_iterate_le : ∀ K,
    (iterate M R Q n K).time ≤ K * (143 * M.time + 44 * n + 11 * R.time + 185) + Q.time
  | 0 => by simp [iterate_zero]
  | K + 1 => by
    have h1 := Machine.time_andThenLin_le (Carry.onFirst M n) (R.andThenLin (iterate M R Q n K))
    have h2 := Machine.time_andThenLin_le R (iterate M R Q n K)
    have h3 := Carry.time_onFirst_le M n
    have h4 := time_iterate_le K
    rw [iterate_succ]
    rw [Nat.succ_mul]
    omega

/-- The cost factor of one round. -/
def iterFactor (M R : Machine) (n : ℕ) : ℕ :=
  250000000000 * Carry.onFirstFactor n * R.cost * M.cost

/-- **The cost of `K` rounds**: at most `iterFactor M R n ^ K` times the cost of `Q`. -/
theorem cost_iterate_le : ∀ K, (iterate M R Q n K).cost ≤ iterFactor M R n ^ K * Q.cost
  | 0 => by simp [iterate_zero]
  | K + 1 => by
    have h1 := Machine.cost_andThenLin_le_mul (Carry.onFirst M n) (R.andThenLin (iterate M R Q n K))
    have h2 := Machine.cost_andThenLin_le_mul R (iterate M R Q n K)
    have h3 := Carry.cost_onFirst_le M n
    have h4 := cost_iterate_le K
    rw [iterate_succ]
    calc ((Carry.onFirst M n).andThenLin (R.andThenLin (iterate M R Q n K))).cost
        ≤ 500000 * (Carry.onFirst M n).cost * (R.andThenLin (iterate M R Q n K)).cost := h1
      _ ≤ 500000 * (Carry.onFirstFactor n * M.cost) *
            (500000 * R.cost * (iterFactor M R n ^ K * Q.cost)) := by gcongr; exact h2.trans (by gcongr)
      _ = iterFactor M R n ^ (K + 1) * Q.cost := by rw [iterFactor, pow_succ]; ring

end Foundations.Iterate
