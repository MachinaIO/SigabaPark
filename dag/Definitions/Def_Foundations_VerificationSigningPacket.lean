import Definitions.Def_Foundations_VerificationSigningGate
import Definitions.Def_Foundations_MACChallengeIDLocalJournalCost

/-! The signing handler prepares either the live request or a guaranteed invalid dummy.
Its private flag distinguishes even valid messages whose signed tag is empty. -/
namespace Foundations.VerificationSigningPacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open VerificationReplay (W Signed)
open VerificationCapture (Cursor wire)
open VerificationDenyTape (history pair)
open MACChallengeIDLocalJournalTape (staged unpack unpack_run pack pack_run)
open SigChallengeIDJournalFrame (outer)
open MultiTapeTM (frame)
open VerificationSigningGate (allowed mid gate)

def dummy (p : MAC.Params) : W := List.replicate (p.msgLens.sup id+1) false
theorem invalid (p : MAC.Params) : ¬ MAC.IsMsg p (dummy p) := by
  intro h
  change (dummy p).length∈p.msgLens at h
  simp [dummy] at h
  have z := Finset.le_sup (f:=id) h
  change p.msgLens.sup id+1≤p.msgLens.sup id at z;omega
def dest (p : MAC.Params) (q : W) (v : Cursor) := if allowed p q v=[] then dummy p else q
def room (p : MAC.Params) (T : ℕ) := max T (dummy p).length
def ask (p : MAC.Params) (T L C : ℕ) : Prog 12 := unpack C ⨾ gate p.msgLens T ⨾
  .ifBlank 11 (putW 5 (dummy p)) (.prim (.copy 5 0)) ⨾
  frmN 4 5 (room p T) ⨾ NumberKit.emitW 4 (List.replicate L true)
def pending (p : MAC.Params) (q log : W) (v : Cursor) (L : ℕ) :=
  Function.update (mid q log v p) 4 (frame (dest p q v)++List.replicate L true)

theorem prep (p : MAC.Params) (T L C : ℕ) (q log : W) (v : Cursor) (hq : q.length≤T) (hv : (wire v).length≤C) :
    (ask p T L C).run (outer q [] (frame (wire v)++log))=pending p q log v L := by
  have len : (dest p q v).length≤room p T := by unfold dest room;split <;> omega
  have select : (.ifBlank 11 (putW 5 (dummy p)) (.prim (.copy 5 0)) : Prog 12).run (mid q log v p)=
      Function.update (mid q log v p) 5 (dest p q v) := by
    simp [run_ifBlank,mid,dest,run_putW,run_prim,Prim.apply,staged,outer,Inline.layout,apply_ite]
    split <;> simp_all
  simp only [ask,run_seq,unpack_run _ _ _ _ hv,VerificationSigningGate.law p T q log v hq,select]
  rw [run_frmN (o:=4) (a:=5) (by decide) _ _ (by simpa using len),NumberKit.run_emitW]
  funext i;fin_cases i <;> simp [pending,mid,staged,outer,Inline.layout]

def store (T L C : ℕ) : Prog 12 :=
  .prim (.copy 1 3) ⨾ .prim (.clear 4) ⨾ .prim (.copy 5 0) ⨾ frmN 4 5 T ⨾ frmN 4 3 L ⨾
  frmN 5 4 (2*T+2*L+2) ⨾ appendP 5 2 C ⨾ .prim (.copy 2 5) ⨾ .prim (.clear 5)
def post (T L C : ℕ) : Prog 12 :=
  .ifBlank 11 (.prim (.clear 3) ⨾ .prim (.clear 4)) (store T L C) ⨾ .prim (.clear 11) ⨾ pack C

def next (p : MAC.Params) (q t log : W) (v : Cursor) := if allowed p q v=[] then log else frame (pair (q,t))++log
def reply (p : MAC.Params) (q t : W) (v : Cursor) := if allowed p q v=[] then [] else t

theorem save (p : MAC.Params) (T L C : ℕ) (q t log : W) (v : Cursor) (hq : q.length≤T) (ht : t.length≤L)
    (hl : log.length≤C) (hs : (next p q t log v).length≤C) (hv : (wire (VerificationCapture.step v true q)).length≤C) :
    (post T L C).run (Function.update (pending p q log v L) 3 t)=
      outer q (reply p q t v) (frame (wire (VerificationCapture.step v true q))++next p q t log v) := by
  let base := wire (VerificationCapture.step v true q)
  have middle : ((.ifBlank 11 (.prim (.clear 3) ⨾ .prim (.clear 4)) (store T L C) ⨾ .prim (.clear 11)) : Prog 12).run
      (Function.update (pending p q log v L) 3 t)=staged q (reply p q t v) base (next p q t log v) := by
    simp only [run_seq,run_ifBlank]
    by_cases disabled : allowed p q v=[]
    · rw [if_pos (by simpa [pending,mid] using disabled)]
      funext i;fin_cases i <;> simp [run_seq,run_prim,Prim.apply,pending,mid,staged,outer,Inline.layout,reply,next,disabled,base]
    · rw [if_neg (by simpa [pending,mid] using disabled)]
      simp only [store,run_seq,run_prim,Prim.apply]
      rw [run_frmN (o:=4) (a:=5) (by decide) _ _ (by simpa [pending,mid,staged,outer,Inline.layout] using hq),
        run_frmN (o:=4) (a:=3) (by decide) _ _ (by simpa using ht),
        run_frmN (o:=5) (a:=4) (by decide) _ _ (by simp [pending,mid,staged,outer,Inline.layout];omega),
        run_appendP (by decide)]
      funext i;fin_cases i <;> simp [pending,mid,staged,outer,Inline.layout,reply,next,disabled,base,pair,
        encodeTuple_cons,encodeTuple_nil,List.take_of_length_le hl,List.drop_eq_nil_of_le hl]
  change (pack C).run _=_
  simp only [run_seq] at middle
  rw [middle,pack_run _ _ _ _ _ hv hs]
end Foundations.VerificationSigningPacket
