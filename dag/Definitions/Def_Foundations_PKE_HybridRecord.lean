import Definitions.Def_Foundations_PKE_HybridForward

/-!
# Recording a ciphertext in the forwarding routine's serialized state

The input on tape 0 is exactly `stateWord j (pk, cs)` and tape 1 contains the
reply. The loop-free phase decodes the schedule, log and key, drops one schedule
bit, appends the framed ciphertext and rewrites the three fields. Its program
size is linear in the field bound, irrespective of the contents of the log.
-/

namespace Foundations.PKE.HybridRelay

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM Turing

def recordState (W : ℕ) : Prog 8 :=
  rdN 2 0 5 W ⨾ rdN 3 0 5 W ⨾ rdN 4 0 5 W ⨾
    .prim (.tail 2) ⨾ .prim (.copy 7 1) ⨾ frmN 3 7 W ⨾
    frmN 0 2 W ⨾ frmN 0 3 W ⨾ frmN 0 4 W

theorem recordState_lf (W : ℕ) : (recordState W).LoopFree :=
  ⟨lf_rdN .., lf_rdN .., lf_rdN .., trivial, trivial, lf_frmN .., lf_frmN .., lf_frmN .., lf_frmN ..⟩

theorem recordState_count (W : ℕ) : pcount (recordState W) = 44 * W + 16 := by
  simp only [recordState, pcount, pcount_rdN, pcount_frmN]
  omega

private theorem append_frame (cs : History) (c : List Bool) :
    encodeTuple (cs ++ [c]) = encodeTuple cs ++ MultiTapeTM.frame c := by
  induction cs with
  | nil => simp [Prog.encodeTuple_nil, Prog.encodeTuple_single]
  | cons a cs ih => simp [Prog.encodeTuple_cons, ih, List.append_assoc]

/-- The updated state is exactly the specified three-field tuple. -/
theorem recordState_run (W j : ℕ) (pk : List Bool) (cs : History) (s : Store 8)
    (h0 : s 0 = stateWord j (pk, cs)) (h2 : s 2 = []) (h3 : s 3 = [])
    (h4 : s 4 = []) (h5 : s 5 = []) (hsch : (schedule j cs.length).length < W)
    (hlog : (encodeTuple cs).length < W) (hk : pk.length < W) (hc : (s 1).length ≤ W)
    (hnew : (encodeTuple (cs ++ [s 1])).length ≤ W) :
    Prog.run (recordState W) s 0 = stateWord j (pk, cs ++ [s 1]) := by
  rw [append_frame] at hnew
  have hs0 : s 0 = MultiTapeTM.frame (schedule j cs.length) ++
      (MultiTapeTM.frame (encodeTuple cs) ++ MultiTapeTM.frame pk) := by
    simp [h0, stateWord, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  simp only [recordState, run_seq, run_prim]
  rw [run_rdN (o := (2 : Fin 8)) (x := 0) (d := 5) (by decide) (by decide) (by decide) _ _ W s hs0 h5 hsch,
    run_rdN (o := (3 : Fin 8)) (x := 0) (d := 5) (by decide) (by decide) (by decide) (encodeTuple cs) (MultiTapeTM.frame pk) W _
      (by simp) (by simpa using h5) hlog,
    run_rdN (o := (4 : Fin 8)) (x := 0) (d := 5) (by decide) (by decide) (by decide) pk [] W _ (by simp) (by simpa using h5) hk]
  simp only [Prim.apply]
  rw [run_frmN (o := (3 : Fin 8)) (a := 7) (by decide) W _ (by simpa using hc),
    run_frmN (o := (0 : Fin 8)) (a := 2) (by decide) W _ (by simp [h2]; omega),
    run_frmN (o := (0 : Fin 8)) (a := 3) (by decide) W _ (by simpa [h3] using hnew),
    run_frmN (o := (0 : Fin 8)) (a := 4) (by decide) W _ (by simp [h4]; omega)]
  simp [h2, h3, h4, stateWord, Prog.encodeTuple_cons, Prog.encodeTuple_nil, append_frame,
    schedule, List.tail_drop, List.append_assoc]

theorem recordState_time (W M : ℕ) (cap : Fin 8 → ℕ) (hc : ∀ t, cap t ≤ M) :
    timeBoundT (recordState W) cap ≤ (44 * W + 16) * (2 * (M + (44 * W + 16)) + 5) := by
  simpa only [recordState_count] using timeBoundT_le_pcount _ (recordState_lf W) cap hc

end Foundations.PKE.HybridRelay
