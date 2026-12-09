import Definitions.Def_Foundations_MACChallengeIDJournalPorts
import Definitions.Def_Foundations_SigChallengeIDResponseCost

/-! # Cached verification and signing on the primitive-facing oracle layer
The signing transcript is stored in the wrapper's own private word. A cache
hit returns true locally. A fresh verification inside the cutoff is forwarded.
-/
namespace Foundations.MACChallengeIDOraclePackets
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open SigChallengeIDControlPorts (W)
open VerificationDenyTape (history pair)
open MACChallengeIDLocalJournalTape (Log)
open MultiTapeTM (frame)
abbrev bank (q a st : W) := Inline.layout (m:=21) q a st

def wire (Q L : ℕ) : Prog 24 :=
  .prim (.copy 3 0) ⨾ frmN 21 3 Q ⨾ NumberKit.emitW 21 (unary L) ⨾ .prim (.snoc 19 true)
def sent (q st : W) (L : ℕ) := Function.update (Function.update (bank q [] st) 21 (frame q++unary L)) 19 [true]

theorem wire_run (Q L : ℕ) (q st : W) (hq : q.length≤Q) :
    (wire Q L).run (bank q [] st)=sent q st L := by
  simp only [wire,run_seq,run_prim,Prim.apply]
  rw [run_frmN (o:=21) (a:=3) (by decide) _ _ (by exact hq),NumberKit.run_emitW]
  funext i;fin_cases i <;> simp [bank,Inline.layout,sent]

def recordP (Q L B : ℕ) : Prog 24 :=
  .prim (.copy 1 20) ⨾ .prim (.copy 4 0) ⨾ frmN 3 4 Q ⨾ frmN 3 20 L ⨾
  .prim (.copy 5 2) ⨾ .prim (.clear 2) ⨾ frmN 2 3 (2*Q+2*L+2) ⨾ appendP 2 5 B ⨾
  .prim (.clear 19) ⨾ .prim (.clear 21)

theorem record_run (Q L B : ℕ) (q st z : W) (hq : q.length≤Q) (hz : z.length≤L) (hs : st.length≤B) :
    (recordP Q L B).run (Function.update (sent q st L) 20 z)=bank q z (frame (pair (q,z))++st) := by
  simp only [recordP,run_seq,run_prim,Prim.apply]
  rw [run_frmN (o:=3) (a:=4) (by decide) _ _ (by exact hq),
    run_frmN (o:=3) (a:=20) (by decide) _ _ (by exact hz),
    run_frmN (o:=2) (a:=3) (by decide) _ _ (by simp [sent,bank,Inline.layout];omega),
    run_appendP (by decide : (2:Fin 24)≠5)]
  funext i;fin_cases i <;> simp [sent,bank,Inline.layout,pair,encodeTuple_cons,encodeTuple_nil,List.take_of_length_le hs,List.drop_eq_nil_of_le hs]

def checked (Q R T cut : ℕ) : Prog 24 :=
  .prim (.copy 3 0) ⨾ dropL 3 cut ⨾ .ifBlank 3 (
    ((RejectionTape.program R T).map SigChallengeIDJournalAllocate.emb).map SigChallengeIDPacketRetirement.lo ⨾
    .ifBlank 1 (.prim (.snoc 1 true)) (.prim (.clear 1) ⨾ wire Q 1))
    (.prim (.clear 3) ⨾ .prim (.snoc 1 false))

def mode (cut : ℕ) (q : W) (s : Log) : Option Bool :=
  if q.length≤cut then if q∈s.map pair then some true else none else some false

def middle (q st : W) : Option Bool → Store 24
  | some b => bank q [b] st
  | none => sent q st 1

theorem check_run (Q R T cut : ℕ) (q : W) (s : Log) (hq : q.length≤Q) (hs : s.length≤T)
    (hw : ∀ v∈s,(pair v).length<R) :
    (checked Q R T cut).run (bank q [] (history s))=middle q (history s) (mode cut q s) := by
  let st := history s
  have base : bank q [] st=SigChallengeIDPacketRetirement.halves (SigChallengeIDJournalFrame.outer q [] st) SigChallengeIDPacketRetirement.zero :=
    (SigChallengeIDDispatchPort.ordinary q st).symm
  have test := RejectionTape.law R T (s.map pair) q (by simpa using hs) (by
    intro w h;obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h;exact hw v hv)
  have sub := SigChallengeIDSharedOpenPorts.lift_run _ q [] st (RejectionRouter.rejectWord (s.map pair) q) st test
  have lookup : (((RejectionTape.program R T).map SigChallengeIDJournalAllocate.emb).map SigChallengeIDPacketRetirement.lo).run (bank q [] st)=
      bank q (RejectionRouter.rejectWord (s.map pair) q) st := by
    rw [base,SigChallengeIDPacketRetirement.left,sub];funext i;fin_cases i <;> rfl
  rw [checked,run_seq,run_prim,run_seq,run_dropL,run_ifBlank]
  by_cases hc : q.length≤cut
  · have drop := List.drop_eq_nil_of_le hc
    have reset : Function.update (Function.update (bank q [] st) 3 q) 3 (q.drop cut)=bank q [] st := by
      funext i;fin_cases i <;> simp [drop,bank,Inline.layout]
    change (if q.drop cut=[] then _ else _) = _
    rw [if_pos drop,run_seq]
    change (Prog.ifBlank 1 _ _).run ((((RejectionTape.program R T).map SigChallengeIDJournalAllocate.emb).map SigChallengeIDPacketRetirement.lo).run (Function.update (Function.update (bank q [] st) 3 q) 3 (q.drop cut)))=_
    rw [reset,lookup,run_ifBlank]
    by_cases hit : q∈s.map pair
    · have rw' : RejectionRouter.rejectWord (s.map pair) q=[] := by simp [RejectionRouter.rejectWord,hit]
      rw [rw',if_pos (by rfl)];simp [mode,hc,hit,middle,run_prim,Prim.apply,bank,Inline.layout,st]
      funext i;fin_cases i <;> rfl
    · have rw' : RejectionRouter.rejectWord (s.map pair) q=[false] := by simp [RejectionRouter.rejectWord,hit]
      rw [rw',if_neg (by change ¬[false]=[];simp),run_seq,run_prim]
      have cl : (Prim.clear 1).apply (bank q [false] st)=bank q [] st := by funext i;fin_cases i <;> rfl
      rw [cl,wire_run _ _ _ _ hq];simp [mode,hc,hit,middle,st]
  · have drop : q.drop cut≠[] := fun e => hc (List.drop_eq_nil_iff.mp e)
    change (if q.drop cut=[] then _ else _) = _
    rw [if_neg drop]
    simp only [mode,hc,ite_false,middle,run_seq,run_prim,Prim.apply]
    funext i;fin_cases i <;> rfl

end Foundations.MACChallengeIDOraclePackets
