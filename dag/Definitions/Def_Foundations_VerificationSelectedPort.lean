import Definitions.Def_Foundations_MACChallengeIDLocalJournalTape
import Definitions.Def_Foundations_VerificationCaptureGame
import Definitions.Def_Foundations_VerificationDenyHandler

/-! A native verification-channel handler with one private cursor and signing journal. -/
namespace Foundations.VerificationSelectedPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open VerificationReplay (W Signed)
open VerificationDenyTape (history pair)
open VerificationCapture (Cursor wire)
open MACChallengeIDLocalJournalTape (staged unpack pack unpack_run pack_run inside)
open SigChallengeIDJournalFrame (outer)
open MultiTapeTM (frame)

def decideP (p : MAC.Params) (T N B : ℕ) : Prog 12 :=
  .ifBit 8 (Prog.nop 8) (.prim (.tail 8) ⨾
    .ifBlank 8 (.prim (.copy 8 0) ⨾ .prim (.cons 8 true))
      ((VerificationDenyTape.program p T N B).map SigChallengeIDJournalAllocate.emb))
def program (p : MAC.Params) (T N B C : ℕ) := unpack C ⨾ decideP p T N B ⨾ pack C
noncomputable def answer (p : MAC.Params) (q : W) (s : Signed) : Cursor → W
  | .live (i+1) => if VerificationSelector.fresh p q s then encBit false else []
  | _ => []

theorem select_run (p : MAC.Params) (T N B : ℕ) (v : Cursor) (q : W) (s : Signed)
    (hq : q.length≤T) (hs : s.length≤N) (hw : ∀ z∈s,(pair z).length<B) :
    (decideP p T N B).run (staged q [] (wire v) (history s)) =
      staged q (answer p q s v) (wire (VerificationCapture.step v false q)) (history s) := by
  cases v with
  | closed x => simp [decideP,wire,answer,VerificationCapture.step,run_ifBit,staged,hd,run_nop]
  | live i =>
    cases i with
    | zero =>
      simp only [decideP,wire,answer,VerificationCapture.step,run_ifBit,run_seq,run_prim,Prim.apply,run_ifBlank]
      funext i
      fin_cases i <;> rfl
    | succ i =>
      have eq : (Prim.tail (8:Fin 12)).apply (staged q [] (wire (.live (i+1))) (history s)) =
          staged q [] (wire (.live i)) (history s) := by
        funext j;fin_cases j <;> simp [Prim.apply,staged,wire,List.replicate_succ]
      rw [decideP,run_ifBit,if_neg (by simp [staged,wire,hd]),run_seq,run_prim,eq,run_ifBlank,
        if_neg (by simp [staged,wire])]
      exact inside _ _ _ _ _ _ _ (VerificationDenyTape.law p T N B q s hq hs hw)

theorem law (p : MAC.Params) (T N B C : ℕ) (v : Cursor) (q : W) (s : Signed)
    (hq : q.length≤T) (hs : s.length≤N) (hw : ∀ z∈s,(pair z).length<B)
    (hv : (wire v).length≤C) (hn : (wire (VerificationCapture.step v false q)).length≤C)
    (hl : (history s).length≤C) :
    (program p T N B C).run (outer q [] (frame (wire v)++history s))=
      outer q (answer p q s v) (frame (wire (VerificationCapture.step v false q))++history s) := by
  rw [program,run_seq,unpack_run _ _ _ _ hv,run_seq,select_run p T N B v q s hq hs hw,pack_run _ _ _ _ _ hn hl]

theorem flags (p : MAC.Params) (T N B C : ℕ) :
    (program p T N B C).LoopFree ∧ (program p T N B C).CoinFree := by
  have lf := (SigChallengeIDJournalAllocate.lf_map _).2 (VerificationDenyTape.flags p T N B).1
  have cf := (SigChallengeIDJournalAllocate.cf_map _).trans (VerificationDenyTape.flags p T N B).2
  have cu := cf_rdN (8:Fin 12) 2 9 (C+1)
  have cp := cf_frmN (2:Fin 12) 8 C
  have ca := coinFree_appendP (2:Fin 12) 9 C
  refine ⟨⟨lf_rdN ..,⟨trivial,trivial,⟨trivial,trivial⟩,lf⟩,trivial,trivial,lf_frmN ..,loopFree_appendP ..⟩,?_⟩
  simp only [CoinFree] at *
  simp [program,unpack,pack,decideP,CoinFree,coinFreeB,Prog.nop,cf,cu,cp,ca]

noncomputable def routine (p : MAC.Params) (T N B C D : ℕ) : Relay.FwdRoutine 12 1 :=
  fwdF (liftOps (ops':=1) (XProg.prog (program p T N B C)).compile)
    (VerificationDenyHandler.clock (program p T N B C).pcount D)

theorem native {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : MAC.Params) (T N B C D : ℕ)
    (v : Cursor) (q : W) (s : Signed) (hq : q.length≤T) (hs : s.length≤N) (hw : ∀ z∈s,(pair z).length<B)
    (hv : (wire v).length≤C) (hn : (wire (VerificationCapture.step v false q)).length≤C)
    (hl : (history s).length≤C) (qd : q.length≤D) (capacity : (frame (wire v)++history s).length≤D) :
    Relay.FwdRuns O (routine p T N B C D) (outer q [] (frame (wire v)++history s))
      (fun u => PMF.pure (outer q (answer p q s v) (frame (wire (VerificationCapture.step v false q))++history s),u)) := by
  let P := program p T N B C
  let x := outer q [] (frame (wire v)++history s)
  have fits : Fits x (fun _ => D) := by intro i;fin_cases i <;> simp_all [x,outer,Inline.layout]
  have ht := timeBoundT_le_pcount P (flags ..).1 (fun _ => D) (fun _ => le_rfl)
  have h := SRuns.lift (ops':=1) (srunsProg (.prog P) (ElGamalM.wf_of_lf _ (flags ..).1) (fun _ => D))
  have hh := h.mono (show XProg.timeBoundT (.prog P) (fun _ => D)≤VerificationDenyHandler.clock P.pcount D from ht)
    (P':=fun z => z=x) (fun _ e => e ▸ fits)
  simpa [routine,P,x,XProg.compile,XProg.denote,denote_eq_run_of_coinFree _ (flags ..).2,
    law p T N B C v q s hq hs hw hv hn hl,ProbOracleComp.runWith_sample] using fwdRuns_of_sruns O _ _ hh x rfl

theorem resources (p : MAC.Params) (T N B C D : ℕ) :
    let P := program p T N B C
    (routine p T N B C D).time=P.pcount*(2*(D+P.pcount)+5) ∧
      Fintype.card (routine p T N B C D).State≤60*P.pcount := by
  refine ⟨rfl,?_⟩
  rw [routine,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  exact DHM.size_le_of_loopFree (flags ..).1

end Foundations.VerificationSelectedPort
