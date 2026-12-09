import Definitions.Def_Foundations_LamportSelect

/-!
# The missing-key test for the Lamport signing simulation

The input state holds a unary position. Scanning the message compares this
position with the key selected at each bit and clears the candidate answer on a
match. All comparisons use words held on tapes.
-/

namespace Foundations.LamportGuard

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open Foundations.Lamport Foundations.LamportSelect Foundations.GlueP

/-- A candidate answer is on tape 8. Tape 10 holds the unprocessed message
and tape 11 holds the unary missing-key index. -/
def checkP (i : ℕ) : Prog 42 :=
  (.ifBit 10 (putW 12 (unary (pos i true))) (putW 12 (unary (pos i false)))) ⨾
    .prim (.eq 12 11 13) ⨾
    (.ifBit 13 (.prim (.clear 8)) (Prog.nop 8)) ⨾ .prim (.tail 10)

def scan (i : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 8
  | v+1 => checkP i ⨾ scan (i+1) v

def reveals (i j : ℕ) : List Bool → Bool
  | [] => false
  | b :: bs => decide (pos i b = j) || reveals (i+1) j bs

theorem reveals_iff (i j : ℕ) (m : List Bool) :
    reveals i j m = true ↔ ∃ r < m.length, pos (i+r) (m.getD r false) = j := by
  induction m generalizing i with
  | nil => simp [reveals]
  | cons b bs ih =>
    simp only [reveals, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨r, hr, h⟩)
      · exact ⟨0, by simp, by simpa using h⟩
      · exact ⟨r+1, by simpa using hr, by simpa only [show i+1+r = i+(r+1) by omega, List.getD_cons_succ] using h⟩
    · rintro ⟨r, hr, h⟩
      cases r with
      | zero => left; simpa using h
      | succ r => right; exact ⟨r, by simpa using hr, by simpa only [show i+1+r = i+(r+1) by omega, List.getD_cons_succ] using h⟩

theorem unary_inj (a b : ℕ) : unary a = unary b ↔ a = b :=
  ⟨fun h => by simpa [unary] using congrArg List.length h, fun h => h ▸ rfl⟩

theorem check_fields (i j : ℕ) (b : Bool) (bs : List Bool) (s : Store 42)
    (h10 : s 10 = b :: bs) (h11 : s 11 = unary j) :
    let t := run (checkP i) s
    t 10 = bs ∧ t 11 = unary j ∧ t 8 = if pos i b = j then [] else s 8 := by
  dsimp only
  by_cases he : pos i b = j <;> cases b <;>
    simp [checkP, run_ifBit, run_putW, run_seq, run_prim, Prim.apply, h10, h11, hd, unary_inj, he]

theorem run_scan (i j : ℕ) (m : List Bool) (s : Store 42)
    (h10 : s 10 = m) (h11 : s 11 = unary j) :
    run (scan i m.length) s 8 = if reveals i j m then [] else s 8 := by
  induction m generalizing i s with
  | nil => simp [scan, reveals]
  | cons b bs ih =>
    have h := check_fields i j b bs s h10 h11
    rw [List.length_cons, scan, run_seq, ih _ _ h.1 h.2.1, h.2.2, reveals]
    by_cases e : pos i b = j <;> cases reveals (i+1) j bs <;> simp [e]

theorem lf_scan (i v : ℕ) : (scan i v).LoopFree := by
  induction v generalizing i with
  | zero => trivial
  | succ v ih =>
    exact ⟨⟨⟨loopFree_putW .., loopFree_putW ..⟩, trivial, ⟨trivial, trivial⟩, trivial⟩, ih _⟩

theorem cf_scan (i v : ℕ) : (scan i v).CoinFree := by
  induction v generalizing i with
  | zero => rfl
  | succ v ih =>
    have ht := coinFree_putW (12 : Fin 42) (unary (pos i true))
    have hf := coinFree_putW (12 : Fin 42) (unary (pos i false))
    have h := ih (i+1)
    simp only [Prog.CoinFree] at *
    simp [scan, checkP, Prog.coinFreeB, Prog.nop, ht, hf, h]

theorem count_scan (i v : ℕ) : pcount (scan i v) ≤ v * (4 * (i+v) + 10) + 1 := by
  induction v generalizing i with
  | zero => simp [scan, pcount, Prog.nop]
  | succ v ih =>
    have h := ih (i+1)
    simp only [scan, checkP, pcount, Prog.nop, pcount_putW, unary, List.length_replicate, pos,
      Bool.toNat_true, Bool.toNat_false]
    nlinarith

/-- The candidate signature is computed by the linear scan of framed key pairs.
A second pass tests the missing position against a saved copy of the message. -/
def simP (n v : ℕ) : Prog 42 :=
  .prim (.copy 10 2) ⨾ rounds n v ⨾ scan 0 v

theorem sim_run (n j : ℕ) (xs : List (List Bool)) (m : List Bool) (s : Store 42)
    (hl : xs.length = 2*m.length) (hw : ∀ x ∈ xs, x.length = n)
    (hk : s 1 = encodeTuple xs) (hm : s 2 = m) (hj : s 11 = unary j) (h8 : s 8 = []) :
    run (simP n m.length) s 8 = simAns j xs m := by
  simp only [simP, run_seq, run_prim, Prim.apply]
  rw [run_rounds n m xs _ hl hw (by simp [hk]) (by simp [hm])]
  rw [run_scan 0 j m _ (by simp [hm]) (by simp [hj])]
  have e : reveals 0 j m = true ↔ Needs j m := by simpa [Needs] using reveals_iff 0 j m
  by_cases h : Needs j m
  · simp [simAns, h, e.mpr h]
  · have h' : reveals 0 j m = false := Bool.eq_false_iff.mpr (fun a => h (e.mp a))
    simp [simAns, h, h', h8, realAns]

theorem sim_lf (n v : ℕ) : (simP n v).LoopFree :=
  ⟨trivial, lf_rep _ (round_lf _) _, lf_scan ..⟩

theorem sim_cf (n v : ℕ) : (simP n v).CoinFree := by
  have h := cf_rep (8 : Fin 42) (round_cf (2*n+1)) v
  have h' := cf_scan 0 v
  simp only [Prog.CoinFree] at *
  simp [simP, rounds, Prog.coinFreeB, h, h']

theorem sim_count (n v : ℕ) : pcount (simP n v) ≤
    1 + (v * (6 * (2*n+1) + 6) + 1) + (v * (4*v + 10) + 1) := by
  simp only [simP, pcount, count_rounds]
  have h := count_scan 0 v
  simp only [Nat.zero_add] at h
  omega

theorem scan_other (i v : ℕ) (s : Store 42) (a : Fin 42)
    (ha : a ∉ ([8,10,12,13] : List (Fin 42))) : run (scan i v) s a = s a := by
  induction v generalizing i s with
  | zero => simp [scan]
  | succ v ih =>
    rw [scan, run_seq, ih]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    obtain ⟨a8, a10, a12, a13⟩ := ha
    simp only [checkP, run_seq, run_ifBit, run_prim, Prim.apply]
    split_ifs <;> simp [run_putW, a8, a10, a12, a13]

theorem sim_other (n : ℕ) (xs : List (List Bool)) (m : List Bool) (s : Store 42)
    (hl : xs.length = 2*m.length) (hw : ∀ x ∈ xs, x.length = n)
    (hk : s 1 = encodeTuple xs) (hm : s 2 = m) (a : Fin 42)
    (ha : a ∉ ([1,2,8,10,12,13] : List (Fin 42))) : run (simP n m.length) s a = s a := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
  obtain ⟨a1,a2,a8,a10,a12,a13⟩ := ha
  rw [simP, run_seq, run_seq, scan_other _ _ _ a (by simp [a8,a10,a12,a13])]
  simp only [run_prim, Prim.apply]
  rw [run_rounds n m xs _ hl hw (by simp [hk]) (by simp [hm])]
  simp [a1,a2,a8,a10]

end Foundations.LamportGuard
