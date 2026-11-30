import Definitions.Def_Foundations_GlueP
import SigabaNeoStd.Machines.Prog.LoadB

/-!
# Polynomial-cost glue on arbitrary input words

The bounded loader reads at most one bit beyond its cutoff. This lets both Merkle
reductions reject oversized adversary outputs with a clock fixed before the adversary
runs. The same compiler can ignore its input and emit a fixed word, as required by
the zero-output branches of parallel and sequential PRG composition.
-/

namespace Foundations.GlueP

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM ElGamalM

/-- Compile a loop-free core with the bounded loader, input on 0 and output on 41. -/
noncomputable def boundedM (P : Prog 42) (n : ℕ) : Machine :=
  (XProg.prog P).toMachineB 0 41 n

theorem deterministic_boundedM (P : Prog 42) (hc : P.CoinFree) (n : ℕ) :
    (boundedM P n).Deterministic := XProg.deterministic_toMachineB (.prog P) hc _ _ _

theorem run_boundedM (P : Prog 42) (hl : P.LoopFree) (hc : P.CoinFree) (n : ℕ) (x : List Bool) :
    (boundedM P n).run x = PMF.pure (run P (inputStore 0 (x.take (n + 1))) 41) := by
  rw [boundedM, XProg.run_toMachineB (.prog P) (wf_of_lf _ hl), Kit.law_eq_run_flat_of_coinFree (.prog P) hc,
    PMF.pure_map]
  rfl

theorem cost_boundedM_le (P : Prog 42) (hl : P.LoopFree) (n : ℕ) :
    (boundedM P n).cost ≤ (KM + 6 * 3^42 * 65 * 241) * (n + pcount P + 2)^2 := by
  let X := n + pcount P + 2
  have ht : (boundedM P n).time ≤ KM * X^2 := by
    have h := cost_pM_le P hl (n+1)
    have e : (boundedM P n).time = (pM P (n+1)).time := rfl
    rw [e]
    have he : n + 1 + pcount P + 1 = X := by dsimp [X]; omega
    rw [he] at h
    exact (Nat.le_add_right _ (pM P (n+1)).descLen).trans h
  have hs := GGMRoutine.size_le_pcount42 P hl
  let S := P.size + (n+3) + 2
  have hs' : S ≤ 65 * X := by dsimp [S, X]; omega
  have hbits : Machine.entryBits 42 S 0 ≤ 241 * X := by
    have := GGMRoutine.size_le_self'' S
    simp [Machine.entryBits]
    dsimp [X,S] at *; omega
  have hdesc : (boundedM P n).descLen ≤ 6 * 3^42 * 65 * 241 * X^2 := by
    rw [boundedM, XProg.descLen_toMachineB, XProg.card_state]
    change 6 * S * 3^42 * 3^0 * Machine.entryBits 42 S 0 ≤ _
    calc _ = 6 * 3^42 * (S * Machine.entryBits 42 S 0) := by ring
         _ ≤ 6 * 3^42 * ((65*X) * (241*X)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hs' hbits)
         _ = _ := by ring
  change (boundedM P n).time + (boundedM P n).descLen ≤ _ * X^2
  rw [Nat.add_mul]
  exact Nat.add_le_add ht hdesc

/-- Consume at most n bits and copy them to the output only if the input is exhausted. -/
def truncP (n : ℕ) : Prog 42 :=
  mvL 1 0 n ⨾ .ifBlank 0 (.prim (.copy 41 1)) (.prim (.clear 41))

theorem lf_truncP (n : ℕ) : (truncP n).LoopFree := ⟨lf_mvL _ _ _, trivial, trivial⟩
theorem cf_truncP (n : ℕ) : (truncP n).CoinFree := by
  have h := cf_mvL (1 : Fin 42) 0 n
  simpa [truncP, Prog.CoinFree, Prog.coinFreeB] using h

noncomputable def truncMP (n : ℕ) : Machine := boundedM (truncP n) n

theorem run_truncMP (n : ℕ) (x : List Bool) :
    (truncMP n).run x = PMF.pure (Glue.cut n id [] x) := by
  rw [truncMP, run_boundedM _ (lf_truncP _) (cf_truncP _)]
  simp only [truncP, run_seq, run_mvL (show (1 : Fin 42) ≠ 0 by decide), run_ifBlank]
  by_cases h : x.length ≤ n
  · simp [h, Glue.cut, List.take_of_length_le (show x.length ≤ n+1 by omega),
      Function.update_apply, inputStore, run_prim, Prim.apply, List.drop_eq_nil_iff.mpr h,
      List.take_of_length_le h]
  · have hn : (x.take (n+1)).drop n ≠ [] := by
      rw [ne_eq, List.drop_eq_nil_iff, List.length_take]; omega
    simp [h, hn, Glue.cut, Function.update_apply, inputStore, run_prim, Prim.apply]

theorem cost_truncMP (n : ℕ) :
    (truncMP n).cost ≤ (KM + 6 * 3^42 * 65 * 241) * (3*n+6)^2 := by
  apply (cost_boundedM_le _ (lf_truncP n) n).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [truncP, pcount, pcount_mvL]; omega

/-- Write a fixed word on every input. -/
noncomputable def wordMP (w : List Bool) : Machine := boundedM (putW 41 w) 0

theorem run_wordMP (w x : List Bool) : (wordMP w).run x = PMF.pure w := by
  rw [wordMP, run_boundedM _ (loopFree_putW _ _) (coinFree_putW _ _)]
  simp [run_putW]

theorem cost_wordMP (w : List Bool) :
    (wordMP w).cost ≤ (KM + 6 * 3^42 * 65 * 241) * (w.length+3)^2 := by
  simpa [wordMP, pcount_putW, Nat.add_assoc] using cost_boundedM_le _ (loopFree_putW 41 w) 0

end Foundations.GlueP
