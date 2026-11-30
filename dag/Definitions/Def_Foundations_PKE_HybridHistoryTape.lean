import Definitions.Def_Foundations_PKE_HybridRelayLaw
import SigabaNeoStd.Machines.Prog.FrameOut

/-!
# Updating the ciphertext log and the single-challenge countdown

Tape 0 holds the tuple of ciphertexts, tape 1 the incoming ciphertext, and tape 4
the remaining query schedule. The head of the schedule selects local right encryption
(`true`), the forwarded challenge (`false`), or local left encryption (blank).
The caller runs this phase once per successful encryption, including empty ciphertexts.
-/

namespace Foundations.PKE.HybridRelay

open SigabaNeo SigabaNeo.Tape Turing

/-- Initial schedule after `n` successful encryption queries. -/
def schedule (j n : ℕ) := ((List.replicate j true) ++ [false]).drop n

theorem schedule_head (j n : ℕ) :
    (schedule j n).head? = if n < j then some true else if n = j then some false else none := by
  unfold schedule
  rw [List.head?_drop]
  by_cases h : n < j
  · simp [List.getElem?_append_left (by simpa using h : n < (List.replicate j true).length), h]
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h)]
    by_cases hn : n = j
    · simp [hn]
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [h, hn]

/-- A fixed five-tape program, independent of both the index and the log length. -/
def record : XProg 5 :=
  .seq (XProg.frameApP 0 1 2 3) (.prog (.prim (.tail 4)))

theorem record_wf : record.WF :=
  ⟨XProg.wf_frameApP (by decide) (by decide), trivial⟩

private theorem encode_snoc (cs : History) (c : List Bool) :
    encodeTuple (cs ++ [c]) = encodeTuple cs ++ MultiTapeTM.frame c := by
  induction cs with
  | nil => simp [encodeTuple]
  | cons a cs ih =>
    simp only [List.cons_append, Prog.encodeTuple_cons, ih, List.append_assoc]

/-- Exact final store. Both scratch tapes return blank and the ciphertext tape is preserved. -/
theorem record_law (j : ℕ) (cs : History) (s : Store 5)
    (hlog : s 0 = encodeTuple cs) (h2 : s 2 = []) (h3 : s 3 = [])
    (h4 : s 4 = schedule j cs.length) :
    record.law s = PMF.pure (Function.update (Function.update s 0 (encodeTuple (cs ++ [s 1])))
      4 (schedule j (cs ++ [s 1]).length)) := by
  rw [record, XProg.law_seq, XProg.law_frameApP (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) s h2 h3, PMF.pure_bind, XProg.law_prim]
  simp [Prim.apply, encode_snoc, hlog, h4, schedule, List.tail_drop]

/-- Storage needed for a log of bounded ciphertexts (one frame terminator per reply). -/
theorem log_length_le (cs : History) (L : ℕ) (h : ∀ c ∈ cs, c.length ≤ L) :
    (encodeTuple cs).length ≤ cs.length * (2 * L + 1) := by
  induction cs with
  | nil => simp [encodeTuple]
  | cons c cs ih =>
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have hc := h c (List.mem_cons_self ..)
    rw [Prog.encodeTuple_cons, List.length_append, Prog.length_frame,
      List.length_cons, Nat.succ_mul cs.length (2 * L + 1)]
    omega

/-- Multi-tape PTM realization of the update, with the compiler's clock at the
specified tape capacities. -/
theorem record_compiled (x : List Bool) (cap : Fin 5 → ℕ) (s : Store 5) (out : List Bool)
    (h : Fits s cap) :
    record.compile.RunsWords x s out (record.timeBoundT cap)
      (Cslib.ProbOracleComp.sample (record.denote s)) id (fun _ => []) :=
  XProg.compile_runsWordsT record record_wf x cap s out h

end Foundations.PKE.HybridRelay
