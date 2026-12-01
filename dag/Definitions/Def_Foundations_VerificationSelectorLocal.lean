import Definitions.Def_Foundations_VerificationSelectorState

/-! Setup and capped terminal operations of the shared selector driver. -/
namespace Foundations.VerificationSelectorLocal
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open VerificationReplay (W)
open VerificationCapture (Cursor wire)
open VerificationSelectorExit (value)
open SigChallengeIDJournalFrame (outer)
open MultiTapeTM (frame)
def trim (R : ℕ) : Prog 12 := .prim (.copy 10 1) ⨾ .prim (.clear 1) ⨾ mvL 1 10 R ⨾ .prim (.clear 10)
def program (active : Bool) (R C : ℕ) : Prog 12 :=
  if active then VerificationSelectorExit.program C ⨾ trim R else Prog.nop 1
theorem law (active : Bool) (R C : ℕ) (q log : W) (v : Cursor) (hv : (wire v).length≤C) (hl : log.length≤C) :
    (program active R C).run (outer q [] (frame (wire v)++log))=
      outer q (if active then (value v).take R else []) (frame (wire v)++log) := by
  cases active
  · simp [program,run_nop]
  · simp only [program,ite_true,Bool.true_eq,run_seq,VerificationSelectorExit.law C q log v hv hl]
    simp only [trim,run_seq,run_prim,Prim.apply,run_mvL (by decide : (1:Fin 12)≠10)]
    funext i;fin_cases i <;> simp [outer,Inline.layout]
theorem flags (b : Bool) (R C : ℕ) : (program b R C).LoopFree ∧ (program b R C).CoinFree := by
  cases b
  · exact ⟨trivial,rfl⟩
  · have g := VerificationSelectorExit.flags C
    have f := cf_mvL (1:Fin 12) 10 R
    refine ⟨⟨g.1,trivial,trivial,lf_mvL ..,trivial⟩,?_⟩
    simp only [CoinFree] at *
    simp [program,trim,CoinFree,coinFreeB,g.2,f]
noncomputable def routine (b : Bool) (R C D : ℕ) : Relay.FwdRoutine 12 1 :=
  fwdF (liftOps (ops':=1) (XProg.prog (program b R C)).compile) (VerificationDenyHandler.clock (program b R C).pcount D)
theorem native {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (b : Bool) (R C D : ℕ)
    (v : Cursor) (q log : W) (hv : (wire v).length≤C) (hl : log.length≤C)
    (qd : q.length≤D) (capacity : (frame (wire v)++log).length≤D) :
    Relay.FwdRuns O (routine b R C D) (outer q [] (frame (wire v)++log))
      (fun u => PMF.pure (outer q (if b then (value v).take R else []) (frame (wire v)++log),u)) := by
  let P := program b R C
  let x := outer q [] (frame (wire v)++log)
  have fits : Fits x (fun _ => D) := by intro i;fin_cases i <;> simp_all [x,outer,Inline.layout]
  have ht := timeBoundT_le_pcount P (flags ..).1 (fun _ => D) (fun _ => le_rfl)
  have h := SRuns.lift (ops':=1) (srunsProg (.prog P) (wf_of_lf _ (flags ..).1) (fun _ => D))
  have hh := h.mono (show XProg.timeBoundT (.prog P) (fun _ => D)≤VerificationDenyHandler.clock P.pcount D from ht)
    (P':=fun z => z=x) (fun _ e => e ▸ fits)
  simpa [routine,P,x,XProg.compile,XProg.denote,denote_eq_run_of_coinFree _ (flags ..).2,
    law b R C q log v hv hl,ProbOracleComp.runWith_sample] using fwdRuns_of_sruns O _ _ hh x rfl
end Foundations.VerificationSelectorLocal
