import Definitions.Def_Foundations_SigChallengeIDSlotOpening

/-! # Closing a prover or verifier slot on the native occupancy tape

The query is an index word and the private word contains the current live
bits. Only an all-ones index pointing at a live slot enables the operation.
A successful close clears exactly that bit. Repeated closes, out-of-range
indices and malformed index words preserve every slot and return no token.
-/
namespace Foundations.SigChallengeIDSlotClosing
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing GGMHM Cslib
open SigChallengeIDControlPorts (W port realizes)
abbrev bank := SigChallengeIDControlPorts.tapes
open SigChallengeIDSlotOpening (bits)

def regs (q old idx rest pre : W) : Store 6 :=
  Function.update (Function.update (Function.update (bank q [] old) 3 idx) 4 rest) 5 pre

def testP (B : ℕ) : Prog 6 := .ifBit 4
  (.prim (.copy 2 5) ⨾ .prim (.snoc 2 false) ⨾ .prim (.tail 4) ⨾ appendP 2 4 B ⨾ .prim (.snoc 1 true))
  (Prog.nop 1)

def scanP (B : ℕ) : ℕ → Prog 6
  | 0 => .ifBlank 3 (testP B) (Prog.nop 1)
  | k+1 => .ifBlank 3 (testP B) (.ifBit 3 (.ifBlank 4 (Prog.nop 1)
      (.prim (.snocHead 5 4) ⨾ .prim (.tail 4) ⨾ .prim (.tail 3) ⨾ scanP B k)) (Prog.nop 1))

def cleanup : Prog 6 := .prim (.clear 3) ⨾ .prim (.clear 4) ⨾ .prim (.clear 5)
def program (B : ℕ) := .prim (.copy 3 0) ⨾ .prim (.copy 4 2) ⨾ scanP B B ⨾ cleanup

def result (old pre : W) : W → W → W × W
  | [], true::rest => ([true],pre++false::rest)
  | true::idx, b::rest => result old (pre++[b]) idx rest
  | _, _ => ([],old)

theorem clean (s : Store 6) : cleanup.run s=bank (s 0) (s 1) (s 2) := by
  funext i; fin_cases i <;> simp [cleanup,run_seq,run_prim,Prim.apply,bank,SigChallengeIDControlPorts.tapes,Inline.layout]

theorem at_slot (B : ℕ) (q old pre rest : W) (h : rest.length≤B) :
    cleanup.run ((testP B).run (regs q old [] rest pre)) =
      bank q (result old pre [] rest).1 (result old pre [] rest).2 := by
  cases rest with
  | nil => simp [testP,run_ifBit,regs,run_nop,clean,bank,SigChallengeIDControlPorts.tapes,Inline.layout,result]
  | cons b bs =>
    cases b <;> simp [testP,run_ifBit,regs,run_nop,clean,bank,SigChallengeIDControlPorts.tapes,Inline.layout,result,run_seq,run_prim,
      Prim.apply,run_appendP (by decide : (2:Fin 6)≠4),List.take_of_length_le (show bs.length≤B by simp at h;omega),
      List.append_assoc]

theorem scan_law (B k : ℕ) (q old pre idx rest : W) (hr : rest.length≤B) (hi : idx.length≤k) :
    cleanup.run ((scanP B k).run (regs q old idx rest pre)) =
      bank q (result old pre idx rest).1 (result old pre idx rest).2 := by
  induction k generalizing pre idx rest with
  | zero =>
    obtain rfl : idx=[] := List.length_eq_zero_iff.mp (by omega)
    rw [scanP,run_ifBlank,if_pos (by simp [regs])]
    exact at_slot _ _ _ _ _ hr
  | succ k ih =>
    cases idx with
    | nil => rw [scanP,run_ifBlank,if_pos (by simp [regs])];exact at_slot _ _ _ _ _ hr
    | cons a idx =>
      cases a
      · simp [scanP,run_ifBlank,run_ifBit,regs,clean,run_nop,bank,SigChallengeIDControlPorts.tapes,Inline.layout,result]
      · cases rest with
        | nil => simp [scanP,run_ifBlank,run_ifBit,regs,clean,run_nop,bank,SigChallengeIDControlPorts.tapes,Inline.layout,result]
        | cons b rest =>
          rw [scanP,run_ifBlank,if_neg (by simp [regs]),run_ifBit,if_pos (by simp [regs]),
            run_ifBlank,if_neg (by simp [regs])]
          simp only [run_seq,run_prim]
          have mv : (Prim.tail 3).apply ((Prim.tail 4).apply ((Prim.snocHead 5 4).apply
              (regs q old (true::idx) (b::rest) pre)))=regs q old idx rest (pre++[b]) := by
            funext i;fin_cases i <;> simp [regs,Prim.apply]
          rw [mv,ih _ _ _ (by simp at hr;omega) (by simp at hi;omega)]
          rfl

theorem law (q v : W) (B : ℕ) (hq : q.length≤B) (hv : v.length≤B) :
    (program B).run (bank q [] v)=bank q (result v [] q v).1 (result v [] q v).2 := by
  simp only [program,run_seq,run_prim]
  have eq : (Prim.copy 4 2).apply ((Prim.copy 3 0).apply (bank q [] v))=regs q v q v [] := by
    funext i;fin_cases i <;> simp [regs,bank,SigChallengeIDControlPorts.tapes,Inline.layout,Prim.apply]
  rw [eq,scan_law B B q v [] q v hv hq]

theorem test_shape (B : ℕ) : (testP B).LoopFree ∧ (testP B).CoinFree := by
  have h := coinFree_appendP (2:Fin 6) 4 B
  refine ⟨⟨⟨trivial,trivial,trivial,loopFree_appendP ..,trivial⟩,trivial⟩,?_⟩
  simp only [CoinFree] at *
  simp [testP,coinFreeB,Prog.nop,h]

theorem scan_shape (B k : ℕ) : (scanP B k).LoopFree ∧ (scanP B k).CoinFree := by
  have t := test_shape B
  induction k with
  | zero => exact ⟨⟨t.1,trivial⟩,by simpa [scanP,CoinFree,coinFreeB,Prog.nop] using t.2⟩
  | succ k ih =>
    refine ⟨⟨t.1,⟨⟨trivial,trivial,trivial,trivial,ih.1⟩,trivial⟩⟩,?_⟩
    have a := t.2
    have b := ih.2
    simp only [CoinFree] at *
    simp [scanP,coinFreeB,Prog.nop, *]

theorem shape (B : ℕ) : (program B).LoopFree ∧ (program B).CoinFree := by
  have h := scan_shape B B
  exact ⟨⟨trivial,trivial,h.1,trivial,trivial,trivial⟩,by simpa [program,cleanup,CoinFree,coinFreeB] using h.2⟩

theorem scan_size (B k : ℕ) : (scanP B k).pcount ≤ (k+1)*(2*B+24) := by
  induction k with
  | zero => simp [scanP,testP,Prog.nop,pcount,pcount_appendP];omega
  | succ k ih =>
    simp only [scanP,testP,Prog.nop,pcount,pcount_appendP]
    rw [Nat.succ_mul (k+1)]
    omega

theorem size (B : ℕ) : (program B).pcount ≤ (B+1)*(2*B+24)+5 := by
  simp [program,cleanup,pcount];have := scan_size B B;omega

theorem forwards {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W)
    (q v : W) (B : ℕ) (hq : q.length≤B) (hv : v.length≤B) :
    Relay.FwdRuns O (port ops (program B) B) (bank q [] v)
      (fun u => PMF.pure (bank q (result v [] q v).1 (result v [] q v).2,u)) :=
  realizes O _ (shape B).1 (shape B).2 _ _ _ _ _ hq hv (law q v B hq hv)

end Foundations.SigChallengeIDSlotClosing
