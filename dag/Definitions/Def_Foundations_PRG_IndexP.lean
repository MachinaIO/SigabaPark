import Definitions.Def_Foundations_GlueP

/-!
# Dispatch on a bounded hybrid index

Tape 20 contains a little-endian coin word. The program examines each index below
the number of rounds and runs its branch on an exact match. All other coin words
run a common default. The syntax contains only one copy of each branch and its
cost depends on the number of rounds and coin bits, even if the coin space is larger.
-/
namespace Foundations.PRGIndexP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Lattices.Algo

/-- On tape 21, check agreement with a literal word, recording success on tape 22. -/
def test : List Bool → Prog 42
  | [] => .ifBlank 21 (.prim (.snoc 22 true)) (Prog.nop 22)
  | b :: w =>
    let next := .prim (.tail 21) ⨾ test w
    let fail := Prog.nop 22
    .ifBlank 21 fail (if b then .ifBit 21 next fail else .ifBit 21 fail next)

def probe (w : List Bool) : Prog 42 := .prim (.copy 21 20) ⨾ test w ⨾ .prim (.clear 21)

theorem test_clean (w : List Bool) (s : Store 42) :
    Function.update (run (test w) s) 21 [] =
    Function.update (Function.update s 21 []) 22 (if s 21 = w then s 22 ++ [true] else s 22) := by
  induction w generalizing s with
  | nil =>
    simp only [test, run_ifBlank]; split_ifs <;>
      funext i <;> by_cases hi : i = 21 <;> simp_all [run_prim,Prim.apply,run_nop,Function.update_apply]
  | cons b w ih =>
    cases he : s 21 with
    | nil =>
      simp [test,run_ifBlank,he,run_nop,Function.update_apply]
    | cons a r =>
      cases a <;> cases b <;> simp [test,run_ifBlank,run_ifBit,he,run_nop,run_seq,run_prim,
        Prim.apply,ih,Function.update_apply,Function.update_idem]

theorem run_probe (w : List Bool) (s : Store 42) (h : s 21 = []) (hf : s 22 = []) :
    run (probe w) s = Function.update s 22 (if s 20 = w then [true] else []) := by
  simp only [probe,run_seq,run_prim,Prim.apply,test_clean]
  have e : Function.update s 21 [] = s := h ▸ Function.update_eq_self ..
  simp [Function.update_of_ne,Function.update_idem,e,hf]

theorem lf_test (w : List Bool) : (test w).LoopFree := by
  induction w with
  | nil => exact ⟨trivial,trivial⟩
  | cons b w ih => cases b <;> simp [test,Prog.nop,Prog.LoopFree,ih]

theorem cf_test (w : List Bool) : (test w).CoinFree := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simpa [test,Prog.nop,Prog.CoinFree,Prog.coinFreeB] using ih

theorem pc_test (w : List Bool) : pcount (test w) = 5*w.length+3 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [test,Prog.nop,pcount,ih] <;> omega

/-- Index branches 0 through n-1, with a common default. -/
def select (t : ℕ) (branch : ℕ → Prog 42) (fallback : Prog 42) : ℕ → Prog 42
  | 0 => fallback
  | j+1 => probe (toBits t j) ⨾ .ifBlank 22 (select t branch fallback j)
      (.prim (.clear 22) ⨾ branch j)

theorem run_select (t : ℕ) (branch : ℕ → Prog 42) (fallback : Prog 42) (n : ℕ) (s : Store 42)
    (hs : (s 20).length = t) (h21 : s 21 = []) (h22 : s 22 = []) (hn : n ≤ 2^t) :
    run (select t branch fallback n) s =
      run (if val (s 20) < n then branch (val (s 20)) else fallback) s := by
  induction n with
  | zero => simp [select]
  | succ j ih =>
    have hlt : j < 2^t := by omega
    have hiff : s 20 = toBits t j ↔ val (s 20) = j := by
      constructor
      · intro h; rw [h,val_toBits,Nat.mod_eq_of_lt hlt]
      · intro h; rw [← h,← hs,toBits_val]
    rw [select,run_seq,run_probe _ _ h21 h22,run_ifBlank]
    by_cases hj : val (s 20) = j
    · rw [if_pos (hiff.mpr hj)]
      have e : Function.update s 22 [] = s := h22 ▸ Function.update_eq_self ..
      simp [hj,run_seq,run_prim,Prim.apply,Function.update_idem,e]
    · have hh := ih (show j ≤ 2^t by omega)
      have hn' : val (s 20) < j+1 ↔ val (s 20) < j := by omega
      rw [if_neg (fun e => hj (hiff.mp e))]
      have e : Function.update s 22 [] = s := h22 ▸ Function.update_eq_self ..
      rw [e,if_pos h22,hh,if_congr hn' rfl rfl]

theorem lf_select (t : ℕ) {branch : ℕ → Prog 42} {fallback : Prog 42}
    (hb : ∀ i, (branch i).LoopFree) (hf : fallback.LoopFree) :
    ∀ n, (select t branch fallback n).LoopFree
  | 0 => hf
  | n+1 => ⟨⟨trivial,lf_test _,trivial⟩,lf_select t hb hf n,trivial,hb n⟩

theorem cf_select (t : ℕ) {branch : ℕ → Prog 42} {fallback : Prog 42}
    (hb : ∀ i, (branch i).CoinFree) (hf : fallback.CoinFree) :
    ∀ n, (select t branch fallback n).CoinFree
  | 0 => hf
  | n+1 => by
    have h := cf_select t hb hf n
    have h1 := cf_test (toBits t n)
    simp only [Prog.CoinFree] at *
    simp [select,probe,Prog.coinFreeB,h,h1,hb]

theorem pc_select (t : ℕ) (branch : ℕ → Prog 42) (fallback : Prog 42) (n C : ℕ)
    (hb : ∀ i < n, pcount (branch i) ≤ C) :
    pcount (select t branch fallback n) ≤ pcount fallback + n * (5*t+7+C) := by
  induction n with
  | zero => simp [select]
  | succ j ih =>
    have h := ih fun i hi => hb i (by omega)
    have h' := hb j (by omega)
    rw [Nat.succ_mul]
    calc _ = pcount (select t branch fallback j) + (5*t+7+pcount (branch j)) := by
               simp only [select,probe,pcount,pc_test,length_toBits]; omega
         _ ≤ (pcount fallback + j * (5*t+7+C)) + (5*t+7+C) :=
               Nat.add_le_add h (Nat.add_le_add_left h' _)
         _ = _ := by omega

end Foundations.PRGIndexP
