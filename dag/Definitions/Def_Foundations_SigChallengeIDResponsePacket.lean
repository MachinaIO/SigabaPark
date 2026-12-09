import Definitions.Def_Foundations_SigChallengeIDOptionalQuery
import Definitions.Def_Foundations_SigChallengeIDDispatchSemantics

/-! # Preparing a live signing call from the complete prover packet -/
namespace Foundations.SigChallengeIDResponsePacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM GlueP GGMHM
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (word outer)
open SigChallengeIDPacketRetirement (halves spare dispatch initial)
open SigChallengeIDPacketDispatch (result)
open SigChallengeIDVerifierJournal (journal)
open SigChallengeIDSlotOpening (bits)
open MultiTapeTM (frame)

def widthP (n : ℕ) : Prog 24 :=
  .prim (.copy 3 17) ⨾ .prim (.snoc 3 false) ⨾ dropL 3 n ⨾ .prim (.snoc 4 false) ⨾ .prim (.eq 3 4 5) ⨾
  .prim (.clear 3) ⨾ .prim (.clear 4)
def wire (n L : ℕ) : Prog 24 :=
  .prim (.copy 3 17) ⨾ frmN 21 3 n ⨾ NumberKit.emitW 21 (unary L) ⨾ .prim (.snoc 19 true)
def load (n L : ℕ) : Prog 24 :=
  .ifBit 1 (widthP n ⨾ .ifBit 5 (wire n L) (Prog.nop 1) ⨾ .prim (.clear 5)) (Prog.nop 1)
def loaded (q token st c : W) (n L : ℕ) : Store 24 :=
  let v := halves (outer q token st) (spare c)
  if hd token && decide (c.length=n) then Function.update (Function.update v 21 (frame c++unary L)) 19 [true] else v

theorem load_run (q token st c : W) (n L : ℕ) :
    (load n L).run (halves (outer q token st) (spare c))=loaded q token st c n L := by
  let v := halves (outer q token st) (spare c)
  have width : (c++[false]).drop n=[false] ↔ c.length=n := by
    constructor
    · intro e;have h := congrArg List.length e;simp at h;omega
    · rintro rfl;simp
  have reg : (widthP n).run v=Function.update v 5 [decide (c.length=n)] := by
    funext i;fin_cases i <;> simp [widthP,v,halves,spare,outer,Inline.layout,run_seq,run_prim,Prim.apply,run_dropL,width]
  rw [load,run_ifBit]
  change (if hd token then _ else _) = _
  by_cases ht : hd token=true
  · rw [if_pos ht,run_seq,reg,run_seq,run_ifBit]
    by_cases hc : c.length=n
    · rw [if_pos (by simp [hc,hd])]
      simp only [wire,run_seq,run_prim,Prim.apply]
      rw [run_frmN (o:=21) (a:=3) (by decide) _ _ (by exact hc.le),NumberKit.run_emitW]
      funext i;fin_cases i <;> simp [loaded,ht,hc,v,halves,outer,spare,SigChallengeIDPacketRetirement.zero,Inline.layout]
    · rw [if_neg (by simp [hc,hd]),run_nop,run_prim]
      funext i;fin_cases i <;> simp [Prim.apply,loaded,v,halves,outer,spare,Inline.layout,ht,hc]
  · simp [ht,loaded,run_nop,v]

def start (n L B : ℕ) := dispatch false n B ⨾ load n L
def finish : Prog 24 :=
  .prim (.copy 1 20) ⨾ .prim (.clear 20) ⨾ .prim (.clear 21) ⨾ .prim (.clear 19) ⨾ .prim (.clear 17)

theorem cleaned (q token st c reply : W) (n L : ℕ) :
    finish.run (Function.update (loaded q token st c n L) 20 reply)=Inline.layout (m:=21) q reply st := by
  unfold loaded
  split <;> funext i <;> fin_cases i <;> rfl

theorem flags (n L B : ℕ) : (start n L B).LoopFree ∧ (start n L B).CoinFree := by
  have dispatchFlags := SigChallengeIDDispatchCost.shape false n B
  have dr := cf_dropL (3:Fin 24) n
  have fr := cf_frmN (21:Fin 24) 3 n
  have wr := NumberKit.coinFree_emitW (21:Fin 24) (unary L)
  constructor
  · simp [start,load,widthP,wire,LoopFree,Prog.nop,dispatchFlags.1,lf_dropL,lf_frmN,DHM.lf_emitW]
  · simp only [CoinFree] at *;simp [start,load,widthP,wire,coinFreeB,Prog.nop,dispatchFlags.2.1, *]

theorem finish_flags : finish.LoopFree ∧ finish.CoinFree := ⟨by simp [finish,LoopFree],rfl⟩

end Foundations.SigChallengeIDResponsePacket
