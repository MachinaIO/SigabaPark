import Definitions.Def_Foundations_GlueP
import Definitions.Def_Foundations_WinternitzR_Sim
import SigabaNeoStd.Machines.Inline.ProgRoutine

/-!
# The fetch channel of the one-time signature reductions

Both reductions keep the adversary's input in the first frame of the state tape.
The handler tests whether the query is empty and reads that frame from a scratch
copy. Its instruction count is linear in the maximum first-field length. Its
running time is affine in the query length even for malformed, oversized queries.
-/

namespace Foundations.LamportFetch

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.ElGamalM Foundations.GlueP

/-- Fetch on the five-tape inline layout. Tape 3 holds the disposable state copy. -/
def prog (B : ℕ) : Prog 5 :=
  .ifBlank 0 (.prim (.copy 3 2) ⨾ rdL 3 4 B [1] ⨾ .prim (.clear 3)) (Prog.nop 0)

theorem lf (B : ℕ) : (prog B).LoopFree :=
  ⟨⟨by trivial, ⟨lf_rdL .., by trivial⟩⟩, by trivial⟩

theorem cf (B : ℕ) : (prog B).CoinFree := by
  have h := cf_rdL (3 : Fin 5) 4 B [1]
  simpa [prog, Prog.CoinFree, Prog.coinFreeB, Prog.nop] using h

theorem count (B : ℕ) : pcount (prog B) = 8 * B + 7 := by
  simp [prog, Prog.nop, pcount, pcount_rdL]; omega

theorem run_fetch (B : ℕ) (b a : List Bool) (tail : List (List Bool)) (ha : a.length < B) :
    run (prog B) (Inline.layout (m := 2) b [] (encodeTuple (a :: tail))) =
      Inline.layout b (if b = [] then a else []) (encodeTuple (a :: tail)) := by
  let s := Inline.layout (m := 2) b [] (encodeTuple (a :: tail))
  change run (prog B) s = _
  have h0 : s 0 = b := rfl
  by_cases hb : b = []
  · simp only [prog, run_ifBlank, h0, hb, ite_true, run_seq, run_prim, Prim.apply]
    rw [run_rdL (by decide : (3 : Fin 5) ≠ 4) B [1] [a] (encodeTuple tail) _
      rfl (by decide) (by decide) (by simpa using ha) (by simp [s, encodeTuple_cons, encodeTuple_nil])
      (by simp [s, Inline.layout])]
    funext i
    fin_cases i <;> simp [updApp, s, Inline.layout, hb]
  · simp [prog, run_ifBlank, h0, hb, s]

/-- The same routine can be embedded in either inline simulator. -/
noncomputable def routine (B : ℕ) : Routine 5 := Routine.ofProg (prog B) 0

theorem states_le (B : ℕ) : (routine B).states ≤ 60 * (8 * B + 7) := by
  rw [routine, Routine.states_ofProg, card_state, ← count]
  exact DHM.size_le_of_loopFree (lf B)

theorem runs (B E : ℕ) (b a : List Bool) (tail : List (List Bool)) (ha : a.length < B)
    (hs : (encodeTuple (a :: tail)).length ≤ E) :
    (routine B).RunsIn ((8 * B + 7) * (2 * (E + (8 * B + 7)) + 5) +
        (2 * (8 * B + 7)) * b.length)
      (Inline.layout (m := 2) b [] (encodeTuple (a :: tail)))
      (PMF.pure (Inline.layout b (if b = [] then a else []) (encodeTuple (a :: tail)))) := by
  let L := E + b.length
  have hm : maxLen (Inline.layout (m := 2) b [] (encodeTuple (a :: tail))) ≤ L := by
    apply Finset.sup_le
    intro i _
    fin_cases i <;> simp [Inline.layout, L]; omega
  have h := Routine.runs_ofProg (prog B) (wf_of_lf _ (lf B)) L _ hm
  rw [law_eq_run_of_coinFree _ (cf B), run_fetch B b a tail ha] at h
  have hr := (Routine.runs_iff_runsIn _ _ _).1 h
  have ht := timeBound_le_pcount (prog B) (lf B) L
  rw [count] at ht
  exact Routine.RunsIn.mono (show (routine B).RunsIn ((prog B).timeBound L) _ _ from hr)
    (ht.trans (le_of_eq (by dsimp [L]; ring)))

/-- On admissible Lamport states this realizes the joint oracle at address 1. -/
theorem runs_lamport (p : Lamport.Params) (b : List Bool) (s : LamportR.St)
    (hs : LamportR.InvSt p s) :
    let B := LamportR.advLen p + 1
    let c := 8 * B + 7
    (routine B).RunsIn (c * (2 * (LamportR.stLen p + c) + 5) + 2 * c * b.length)
      (Inline.layout (m := 2) b [] (LamportR.encSt s))
      ((LamportR.jointO p (1, b) s).map fun r => Inline.layout b r.1 (LamportR.encSt r.2)) := by
  have h := runs (LamportR.advLen p + 1) (LamportR.stLen p) b s.1
    [List.replicate s.2.1 true, encodeTuple s.2.2.1, [s.2.2.2]]
    (Nat.lt_succ_of_le hs.adv) (LamportR.length_encSt_le p s hs)
  dsimp only
  by_cases hb : b = [] <;> simpa [LamportR.jointO, LamportR.encSt, hb] using h

/-- The Winternitz table simulation uses the same first frame and fetch protocol. -/
theorem runs_winternitz (p : Winternitz.Params) (P : List Bool → List ℕ) (b : List Bool)
    (s : LamportR.St) (hs : WinternitzR.InvW p s) :
    let B := WinternitzR.advLenW p + 1
    let c := 8 * B + 7
    (routine B).RunsIn (c * (2 * (WinternitzR.stLenW p + c) + 5) + 2 * c * b.length)
      (Inline.layout (m := 2) b [] (LamportR.encSt s))
      ((WinternitzR.jointOW p P (1, b) s).map fun r => Inline.layout b r.1 (LamportR.encSt r.2)) := by
  have h := runs (WinternitzR.advLenW p + 1) (WinternitzR.stLenW p) b s.1
    [List.replicate s.2.1 true, encodeTuple s.2.2.1, [s.2.2.2]]
    (Nat.lt_succ_of_le hs.adv) (WinternitzR.length_encSt_le p s hs)
  dsimp only
  by_cases hb : b = [] <;> simpa [WinternitzR.jointOW, LamportR.encSt, hb] using h

end Foundations.LamportFetch
