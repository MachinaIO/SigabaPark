import Mathlib.Data.Bool.Count
import Definitions.Def_Foundations_IndependentVote
import Definitions.Def_Foundations_MultiKeyQueryTape

/-! Majority decision on t independent Boolean observations with a fixed tie rule. -/
namespace Foundations.IndependentVoteTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP
open MeasureTheory IndependentVote

def tally : ℕ → Prog 42
  | 0 => nop 0
  | t+1 => .ifBit 0 (.prim (.cons 9 true)) (.prim (.cons 10 true)) ⨾ .prim (.tail 0) ⨾ tally t

def compareCounts : ℕ → Prog 42
  | 0 => .ifBlank 9 (putW 41 [false]) (putW 41 [true])
  | t+1 => .ifBlank 9 (putW 41 [false]) (.ifBlank 10 (putW 41 [true])
      (.prim (.tail 9) ⨾ .prim (.tail 10) ⨾ compareCounts t))

theorem tally_run (xs : List Bool) (s : Store 42) (h : s 0=xs) :
    let v := run (tally xs.length) s
    (v 9).length=(s 9).length+xs.count true ∧ (v 10).length=(s 10).length+xs.count false := by
  induction xs generalizing s with
  | nil => simp [tally,run_nop]
  | cons x xs ih =>
    cases x
    · have e := ih (Function.update (Function.update s 10 (true :: s 10)) 0 xs) (by simp)
      simpa [tally,run_seq,run_ifBit,h,run_prim,Prim.apply,Function.update_apply,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
    · have e := ih (Function.update (Function.update s 9 (true :: s 9)) 0 xs) (by simp)
      simpa [tally,run_seq,run_ifBit,h,run_prim,Prim.apply,Function.update_apply,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e

theorem cmp_run (t : ℕ) (s : Store 42) (h : (s 10).length ≤ t) :
    run (compareCounts t) s 41 = [decide ((s 10).length < (s 9).length)] := by
  induction t generalizing s with
  | zero =>
    have h0 := List.length_eq_zero_iff.mp (by omega : (s 10).length=0)
    by_cases h9 : s 9=[] <;> simp [compareCounts,run_ifBlank,h0,h9,run_putW,List.length_pos_iff]
  | succ t ih =>
    by_cases h9 : s 9=[]
    · simp [compareCounts,run_ifBlank,h9,run_putW]
    by_cases h10 : s 10=[]
    · simp [compareCounts,run_ifBlank,h9,h10,run_putW,List.length_pos_iff]
    simp only [compareCounts,run_ifBlank,if_neg h9,if_neg h10,run_seq,run_prim,Prim.apply]
    rw [ih _ (by simp [Function.update_apply];omega)]
    simp [Function.update_apply]
    have := List.length_pos_iff.mpr h9
    have := List.length_pos_iff.mpr h10
    omega

def code (t : ℕ) := tally t ⨾ compareCounts t
noncomputable def machine (t : ℕ) := pM (code t) t

theorem flags (t : ℕ) : (code t).LoopFree ∧ (code t).CoinFree := by
  have a := coinFree_putW (41:Fin 42) [false]
  have b := coinFree_putW (41:Fin 42) [true]
  simp only [CoinFree] at *
  have h : (tally t).LoopFree ∧ (tally t).coinFreeB ∧ (compareCounts t).LoopFree ∧ (compareCounts t).coinFreeB := by
    induction t with
    | zero => simp [tally,compareCounts,nop,LoopFree,coinFreeB,loopFree_putW,a,b]
    | succ t ih => simp [tally,compareCounts,LoopFree,coinFreeB,loopFree_putW,a,b,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
  simp [code,LoopFree,coinFreeB,h.1,h.2.1,h.2.2.1,h.2.2.2]

def majority (xs : List Bool) := decide (xs.count false < xs.count true)

theorem law (t : ℕ) (xs : List Bool) (hl : xs.length=t) : (machine t).run xs = PMF.pure [majority xs] := by
  subst t
  have h := tally_run xs (inputStore 0 xs) (by simp [inputStore])
  change _ = 0+_ ∧ _ = 0+_ at h
  simp only [Nat.zero_add] at h
  rw [machine,run_pM _ (flags ..).1 (flags ..).2 _ _ le_rfl,code,run_seq,cmp_run _ _ (h.2.trans_le List.count_le_length)]
  simp [majority,h]

theorem cost (t : ℕ) : (machine t).cost ≤ KM*(20*t+20)^2 := by
  have h : pcount (tally t) ≤ 5*t+1 ∧ pcount (compareCounts t) ≤ 10*t+5 := by
    induction t with
    | zero => simp [tally,compareCounts,nop,pcount,pcount_putW]
    | succ t ih => simp [tally,compareCounts,pcount,pcount_putW];omega
  apply (cost_pM_le _ (flags ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [code,pcount]
  omega

theorem misses {α : Type*} (vote : α → Bool) (target : Bool) (t : ℕ) (xs : Fin t → α) :
    (∑ i, miss vote target (xs i)) = ((List.ofFn (fun i => vote (xs i))).count (!target) : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ,ih]
    cases target <;> cases h : vote (xs 0) <;> simp [miss,h,Nat.cast_add,add_comm]

theorem error (n k t : ℕ) (ht : 0<t) (cipher : (Fin k → Bool) → BlockCipher.Perms n)
    (key : Fin k → Bool) (u v : Finset (Fin n)) (s : Finset (Fin k)) (ε : ℝ) (hε : 0≤ε)
    (bias : (∫ x, miss (linearVote (cipher key) u v) (parity s key) x ∂uniform n) ≤ 1/2-ε) :
    (Measure.pi (fun _ : Fin t => uniform n)).real
      {xs | (machine t).run (List.ofFn (fun i => linearVote (cipher key) u v (xs i))) ≠ PMF.pure [parity s key]} ≤
        Real.exp (-(t : ℝ)*ε^2/2) := by
  refine (measureReal_mono ?_).trans (linear_tail n k t ht cipher key u v s ε hε bias)
  intro xs h
  let ws := List.ofFn (fun i => linearVote (cipher key) u v (xs i))
  have hl : ws.length=t := by simp [ws]
  have hm : majority ws ≠ parity s key := by
    intro he
    exact h ((law t ws hl).trans (he ▸ rfl))
  change (t : ℝ)/2 ≤ ∑ i, miss _ _ (xs i)
  rw [misses]
  change (t : ℝ)/2 ≤ (ws.count (!(parity s key)) : ℝ)
  have cnt := List.count_true_add_count_false ws
  rw [hl] at cnt
  have natBound : t ≤ ws.count (!(parity s key)) * 2 := by
    cases hb : parity s key <;> simp [hb,majority] at hm ⊢ <;> omega
  apply (div_le_iff₀ (by norm_num : 0<(2:ℝ))).mpr
  exact_mod_cast natBound

end Foundations.IndependentVoteTape
