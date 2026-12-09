import Definitions.Def_Foundations_VerificationSelectedPort

/-! Native terminal projection from the retained verification cursor and signing journal. -/
namespace Foundations.VerificationSelectorExit
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open VerificationReplay (W Signed)
open VerificationDenyTape (history)
open VerificationCapture (Cursor wire)
open MACChallengeIDLocalJournalTape (staged unpack pack unpack_run pack_run)
open SigChallengeIDJournalFrame (outer)
open MultiTapeTM (frame)

def value : Cursor → W
  | .live _ => []
  | .closed w => w
def readout : Prog 12 := .ifBit 8 (.prim (.copy 1 8) ⨾ .prim (.tail 1)) (Prog.nop 1)
def program (C : ℕ) := unpack C ⨾ readout ⨾ pack C
theorem read (q log : W) (v : Cursor) :
    readout.run (staged q [] (wire v) log)=staged q (value v) (wire v) log := by
  cases v <;> simp [readout,staged,wire,value,run_ifBit,hd,run_nop,run_seq,run_prim,Prim.apply]
  funext i;fin_cases i <;> rfl
theorem law (C : ℕ) (q log : W) (v : Cursor) (hv : (wire v).length≤C) (hl : log.length≤C) :
    (program C).run (outer q [] (frame (wire v)++log))=outer q (value v) (frame (wire v)++log) := by
  simp only [program,run_seq,unpack_run _ _ _ _ hv,read,pack_run _ _ _ _ _ hv hl]

theorem flags (C : ℕ) : (program C).LoopFree ∧ (program C).CoinFree := by
  have cu := cf_rdN (8:Fin 12) 2 9 (C+1)
  have cp := cf_frmN (2:Fin 12) 8 C
  have ca := coinFree_appendP (2:Fin 12) 9 C
  refine ⟨⟨lf_rdN ..,⟨⟨trivial,trivial⟩,trivial⟩,trivial,trivial,lf_frmN ..,loopFree_appendP ..⟩,?_⟩
  simp only [CoinFree] at *
  simp [program,unpack,pack,readout,CoinFree,coinFreeB,Prog.nop,cu,cp,ca]
noncomputable def routine (C D : ℕ) : Relay.FwdRoutine 12 1 :=
  fwdF (liftOps (ops':=1) (XProg.prog (program C)).compile) (VerificationDenyHandler.clock (program C).pcount D)
theorem native {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (C D : ℕ)
    (v : Cursor) (q log : W) (hv : (wire v).length≤C) (hl : log.length≤C)
    (qd : q.length≤D) (capacity : (frame (wire v)++log).length≤D) :
    Relay.FwdRuns O (routine C D) (outer q [] (frame (wire v)++log))
      (fun u => PMF.pure (outer q (value v) (frame (wire v)++log),u)) := by
  let P := program C
  let x := outer q [] (frame (wire v)++log)
  have fits : Fits x (fun _ => D) := by intro i;fin_cases i <;> simp_all [x,outer,Inline.layout]
  have ht := timeBoundT_le_pcount P (flags ..).1 (fun _ => D) (fun _ => le_rfl)
  have h := SRuns.lift (ops':=1) (srunsProg (.prog P) (wf_of_lf _ (flags ..).1) (fun _ => D))
  have hh := h.mono (show XProg.timeBoundT (.prog P) (fun _ => D)≤VerificationDenyHandler.clock P.pcount D from ht)
    (P':=fun z => z=x) (fun _ e => e ▸ fits)
  simpa [routine,P,x,XProg.compile,XProg.denote,denote_eq_run_of_coinFree _ (flags ..).2,
    law C q log v hv hl,ProbOracleComp.runWith_sample] using fwdRuns_of_sruns O _ _ hh x rfl

theorem resources (C D : ℕ) : (routine C D).time=(program C).pcount*(2*(D+(program C).pcount)+5) ∧
    Fintype.card (routine C D).State≤60*(program C).pcount := by
  refine ⟨rfl,?_⟩
  rw [routine,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  exact DHM.size_le_of_loopFree (flags ..).1
end Foundations.VerificationSelectorExit
