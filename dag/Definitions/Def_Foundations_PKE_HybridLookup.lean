import Definitions.Def_Foundations_PKE_HybridHistoryTape
import Definitions.Def_Foundations_HashSign_SProgs

/-!
# A decryption-query membership test for the single-challenge reduction

Tape 0 holds the persistent framed history, tape 1 holds the decryption query,
tape 2 is a working copy of the history, tape 3 holds one decoded ciphertext,
tape 4 is the answer flag and tape 5 is the frame reader's scratch tape.
The program size depends on the entry and query-count bounds alone.
-/

namespace Foundations.PKE.HybridRelay

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Foundations.ElGamalM Turing

/-- Scan at most `n` entries, each strictly shorter than `W`. -/
def scan (W : ℕ) : ℕ → Prog 6
  | 0 => .prim (.clear 4)
  | n + 1 => .ifBlank 2 (.prim (.clear 4))
      (.seq (.prim (.clear 3)) (.seq (rdN 3 2 5 W) (.seq (.prim (.eq 1 3 4))
        (.ifBit 4 (Prog.nop 4) (scan W n)))))

/-- Test membership on a copy of the log and clear the scratch tapes. -/
def lookup (W n : ℕ) : Prog 6 :=
  .seq (.prim (.copy 2 0)) (.seq (scan W n) (.seq (.prim (.clear 2)) (.prim (.clear 3))))

theorem scan_result (W : ℕ) : ∀ (n : ℕ) (cs : History) (s : Store 6),
    cs.length ≤ n → (∀ c ∈ cs, c.length < W) → s 2 = encodeTuple cs → s 5 = [] →
    (Prog.run (scan W n) s) 4 = if s 1 ∈ cs then [true] else [] := by
  intro n
  induction n with
  | zero =>
    intro cs s hn _ _ _
    have hcs : cs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hcs, scan, run_prim, Prim.apply]
  | succ n ih =>
    intro cs s hn hW h2 h5
    rw [scan, run_ifBlank]
    cases cs with
    | nil => simp [h2, encodeTuple, run_prim, Prim.apply]
    | cons c cs =>
      rw [Prog.encodeTuple_cons] at h2
      have hne : s 2 ≠ [] := by
        rw [h2]; simp [MultiTapeTM.frame]
      rw [if_neg hne, run_seq, run_prim, run_seq, run_rdN (by decide) (by decide)
        (by decide) c (encodeTuple cs) W _ (by simpa [Prim.apply] using h2)
          (by simpa [Prim.apply] using h5) (hW c (by simp)), run_seq, run_prim, run_ifBit]
      by_cases he : s 1 = c
      · simp [Prim.apply, hd, he, run_nop]
      · simp only [Prim.apply, Function.update_of_ne (by decide : (1 : Fin 6) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 6) ≠ 3),
          Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2), Function.update_self,
          List.nil_append, hd, List.headD_cons, decide_eq_true_eq, he, ite_false]
        rw [ih cs _ (by simpa using hn) (fun c hc => hW c (List.mem_cons_of_mem _ hc))
          (by simp) (by simpa using h5)]
        simp [he]

theorem lookup_result (W n : ℕ) (cs : History) (s : Store 6) (hn : cs.length ≤ n)
    (hW : ∀ c ∈ cs, c.length < W) (h0 : s 0 = encodeTuple cs) (h5 : s 5 = []) :
    (Prog.run (lookup W n) s) 4 = if s 1 ∈ cs then [true] else [] := by
  simp only [lookup, run_seq, run_prim, Prim.apply]
  simp [scan_result W n cs (Function.update s 2 (s 0)) hn hW (by simpa using h0)
    (by simpa using h5)]

theorem scan_lf (W : ℕ) : ∀ n, (scan W n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨trivial, trivial, lf_rdN .., trivial, trivial, scan_lf W n⟩

theorem lookup_lf (W n : ℕ) : (lookup W n).LoopFree :=
  ⟨trivial, scan_lf W n, trivial, trivial⟩

theorem scan_count (W : ℕ) : ∀ n, pcount (scan W n) = n * (8 * W + 8) + 1
  | 0 => by simp [scan, pcount]
  | n + 1 => by simp only [scan, Prog.nop, pcount, pcount_rdN, scan_count]; ring

theorem lookup_time (W n M : ℕ) (cap : Fin 6 → ℕ) (hcap : ∀ i, cap i ≤ M) :
    timeBoundT (lookup W n) cap ≤ (n * (8 * W + 8) + 4) *
      (2 * (M + (n * (8 * W + 8) + 4)) + 5) := by
  have h := timeBoundT_le_pcount _ (lookup_lf W n) cap hcap
  have hc : pcount (lookup W n) = n * (8 * W + 8) + 4 := by
    simp only [lookup, pcount, scan_count]; omega
  rwa [hc] at h

theorem scan_coinFree (W : ℕ) : ∀ n, (scan W n).CoinFree
  | 0 => rfl
  | n + 1 => by
    have h1 := cf_rdN (3 : Fin 6) 2 5 W
    have h2 := scan_coinFree W n
    simpa only [CoinFree, scan, Prog.nop, coinFreeB, Bool.true_and, Bool.and_true,
      Bool.and_eq_true] using And.intro h1 h2

theorem lookup_coinFree (W n : ℕ) : (lookup W n).CoinFree := by
  simpa [lookup, CoinFree, coinFreeB] using scan_coinFree W n

private theorem scan_keeps {i : Fin 6} (hi2 : i ≠ 2) (hi3 : i ≠ 3) (hi4 : i ≠ 4)
    (hi5 : i ≠ 5) (W : ℕ) : ∀ n, (scan W n).Preserves i
  | 0 => by simp [scan, Prog.Preserves, Prim.writes, hi4]
  | n + 1 => by
    have hr := HashSignS.pres_rdN hi3 hi2 hi5 W
    have hs := scan_keeps hi2 hi3 hi4 hi5 W n
    simpa [scan, Prog.nop, Prog.Preserves, Prim.writes, hi4, hi3] using And.intro hr hs

/-- The test preserves both the persistent history and the current query. -/
theorem lookup_inputs (W n : ℕ) (s : Store 6) (i : Fin 6) (hi : i = 0 ∨ i = 1) :
    Prog.run (lookup W n) s i = s i := by
  apply run_eq_of_preserves _ (lookup_coinFree W n)
  rcases hi with rfl | rfl <;>
    simpa [lookup, Prog.Preserves, Prim.writes] using
      (scan_keeps (W := W) (n := n) (by decide) (by decide) (by decide) (by decide) : (scan W n).Preserves _)

/-- The actual compiled phase with the polynomial clock from `lookup_time`. -/
theorem lookup_compiled (W n M : ℕ) (cap : Fin 6 → ℕ) (hcap : ∀ i, cap i ≤ M)
    (s : Store 6) (hs : Fits s cap) :
    (lookup W n).compile.RunsWords [] s [] ((n * (8 * W + 8) + 4) *
      (2 * (M + (n * (8 * W + 8) + 4)) + 5))
      (Cslib.ProbOracleComp.sample ((lookup W n).denote s)) id (fun _ => []) :=
  (compile_runsWordsT _ (wf_of_lf _ (lookup_lf W n)) [] cap s [] hs).mono
    (lookup_time W n M cap hcap)

end Foundations.PKE.HybridRelay
