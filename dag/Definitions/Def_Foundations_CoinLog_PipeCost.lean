import Definitions.Def_Foundations_CoinLog_PipeMain

/-!
# The two-pass pipeline machine: cost, and the pipeline with a finisher

* `cost_pipeM_le`: `(pipeM N stop T).cost ≤ 101000000 · (Machine.ofPTM N T).cost`. The time is
  `dprepTime k T + 19 T + 29 ≤ 23 T + 4 h + 35` (`h` the digits of the clock), the states
  `h + 6 n + 31` on `k + 5` tapes; `Machine.digit_core` bounds
  `3^k (n + h) (k + 1 + size n + h)` by `60 · cost(ofPTM N T)`, so the digit-counter preparation
  stays linear.
* **`pipeline_main`**: for every closed `N`, `stop`, `T` and every machine `F`, the machine
  `(pipeM N stop T).andThenLin F` has cost at most `500000 · 101000000 · cost(ofPTM N T) · F.cost` and
  output law `twoPassC N stop T (N.initialConfig x) >>= fun cc => F.run (encodeTuple [o₁, o₂])`.
-/

namespace Foundations
namespace Pipe

open SigabaNeo SigabaNeo.Compose SigabaNeo.Compose.DigitPrep Cslib Turing MultiTapeMachine

variable {k n : ℕ}

theorem card_PipeState (T : ℕ) :
    Fintype.card (PipeState k n T) = (Inline.clockDigits k T).length + 6 * n + 31 := by
  simp only [PipeState, Clock.Control, Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
    Fintype.card_bool, Fintype.card_fin, Inline.LStep.card]
  ring

theorem pipeTime_le (T : ℕ) :
    pipeTime k T ≤ 23 * T + 4 * (Inline.clockDigits k T).length + 35 := by
  have := dprepTime_le k T
  unfold pipeTime tEB tJB
  omega

/-- **The cost of the pipeline**: linear in the cost of `N` with its clock `T`. -/
theorem cost_pipeM_le (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ) :
    (pipeM N stop T).cost ≤ 101000000 * (Machine.ofPTM N T).cost := by
  have hcore := (Machine.ofPTM N T).digit_core
  have hTc := (Machine.ofPTM N T).time_le_cost
  have hc1 := (Machine.ofPTM N T).one_le_cost
  have hn : 1 ≤ n := Fin.pos N.initial
  have ht : (Machine.ofPTM N T).tapes = k := rfl
  have hs : (Machine.ofPTM N T).states = n := by
    simp [Machine.ofPTM, Nat.card_eq_fintype_card]
  have htm : (Machine.ofPTM N T).time = T := rfl
  rw [ht, hs, htm] at hcore
  rw [htm] at hTc
  have hpt := pipeTime_le (k := k) T
  have hhT := SigabaNeo.clockDigits_length_le_size k T
  have hsT := size_le_self' T
  rw [Machine.cost, Machine.descLen_eq]
  simp only [pipeM, Machine.time_ofPTMOps, Machine.states_ofPTMOps, Machine.tapes_ofPTMOps,
    card_PipeState]
  generalize (Inline.clockDigits k T).length = h at *
  generalize (Machine.ofPTM N T).cost = X at *
  have hS : h + 6 * n + 31 ≤ 37 * (n + h) := by omega
  have hsize : Nat.size (h + 6 * n + 31) ≤ 6 + Nat.size n + h + 1 := by
    have e1 := Nat.size_le_size hS
    have e2 := SigabaNeo.Compose.size_mul_le 37 (n + h)
    have e3 := size_add_le' n h
    have e4 := size_le_self' h
    have h31 : Nat.size 37 = 6 := by decide
    omega
  have hE : 4 + 4 * (k + 5) + Nat.size (h + 6 * n + 31) ≤ 31 * (k + 1 + Nat.size n + h) := by
    omega
  have hD : 6 * (h + 6 * n + 31) * 3 ^ (k + 5) * (4 + 4 * (k + 5) + Nat.size (h + 6 * n + 31)) ≤
      100339560 * X := by
    calc 6 * (h + 6 * n + 31) * 3 ^ (k + 5) * (4 + 4 * (k + 5) + Nat.size (h + 6 * n + 31))
        ≤ 6 * (37 * (n + h)) * 3 ^ (k + 5) * (31 * (k + 1 + Nat.size n + h)) := by gcongr
      _ = 1672326 * (3 ^ k * (n + h) * (k + 1 + Nat.size n + h)) := by rw [pow_add]; ring
      _ ≤ 1672326 * (60 * X) := by gcongr
      _ = 100339560 * X := by ring
  have hh : h ≤ 60 * X := by
    have : h ≤ 3 ^ k * (n + h) * (k + 1 + Nat.size n + h) := by
      have a1 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
      calc h ≤ n + h := by omega
        _ = 1 * (n + h) * 1 := by ring
        _ ≤ 3 ^ k * (n + h) * (k + 1 + Nat.size n + h) := by gcongr <;> omega
    omega
  refine le_trans (Nat.add_le_add hpt hD) ?_
  omega

/-- **The pipeline with a finisher.** -/
theorem pipeline_main :
    ∃ K : ℕ, ∀ (k n : ℕ) (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ)
      (F : Machine), ∃ B : Machine, B.cost ≤ K * (Machine.ofPTM N T).cost * F.cost ∧
        ∀ x, B.run x = (CoinLog.twoPassC N stop T (N.initialConfig x)).bind
          fun cc => F.run (encodeTuple [cc.1.tapes.output, cc.2.tapes.output]) := by
  refine ⟨500000 * 101000000, fun k n N stop T F => ⟨(pipeM N stop T).andThenLin F, ?_, fun x => ?_⟩⟩
  · have h1 := Machine.cost_andThenLin_le_mul (pipeM N stop T) F
    have h2 := cost_pipeM_le N stop T
    calc ((pipeM N stop T).andThenLin F).cost ≤ 500000 * (pipeM N stop T).cost * F.cost := h1
      _ ≤ 500000 * (101000000 * (Machine.ofPTM N T).cost) * F.cost := by gcongr
      _ = 500000 * 101000000 * (Machine.ofPTM N T).cost * F.cost := by ring
  · rw [Machine.run_andThenLin, run_pipeM_twoPassC, PMF.bind_map]
    rfl

end Pipe
end Foundations
