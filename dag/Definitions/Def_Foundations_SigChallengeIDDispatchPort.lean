import Definitions.Def_Foundations_SigChallengeIDDispatchCost

/-! # Execution of the compiled dispatch port from the ordinary host layout -/
namespace Foundations.SigChallengeIDDispatchPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (outer word)
open SigChallengeIDVerifierJournal (Row journal)
open SigChallengeIDSlotOpening (bits)
open SigChallengeIDPacketRetirement (halves spare initial dispatch)
open SigChallengeIDDispatchCost (shape count routine)

theorem ordinary (q st : W) : initial q st=Inline.layout (m:=21) q [] st := by
  funext i;fin_cases i <;> rfl

theorem runs {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W)
    (ver p t : Bool) (B n : ℕ) (q vk saved : W) (rs : List Row) (ps : List (Option W))
    (hq : q.length≤B) (hw : (word p t vk saved (journal rs) (bits ps)).length≤B)
    (good : SigChallengeIDVerifierRetire.good n rs) :
    let out := SigChallengeIDPacketDispatch.result ver p q rs ps
    Relay.FwdRuns O (routine ops ver n B) (Inline.layout q [] (word p t vk saved (journal rs) (bits ps)))
      (fun u => PMF.pure (halves (outer q out.token (word p t vk saved (journal out.rows) (bits out.provers))) (spare out.payload),u)) := by
  dsimp only
  let st := word p t vk saved (journal rs) (bits ps)
  let s := Inline.layout (m:=21) q [] st
  let P := dispatch ver n B
  have h := shape ver n B
  have fit : Fits s (fun _ => B) := by
    intro i;simp only [s,Inline.layout];split_ifs <;> simp_all [st]
  have loc := SRuns.lift (ops':=ops) (srunsProg (.prog P) (wf_of_lf _ h.1) (fun _ => B))
  have time : (XProg.prog P).timeBoundT (fun _ => B)≤RejectionForward.work (count n B) B := by
    apply (timeBoundT_le_pcount P h.1 _ (fun _ => le_refl B)).trans
    have sz : P.pcount≤count n B := h.2.2
    exact Nat.mul_le_mul sz (by omega)
  have cert := loc.mono time (P':=fun v => v=s) (fun _ e => e ▸ fit)
  have bounds := hw
  simp only [word,SigChallengeIDControlPorts.pack,List.length_cons,List.length_append,MultiTapeTM.length_frame,bits,List.length_map] at bounds
  have eq := SigChallengeIDPacketDispatch.law ver p t B n q vk saved rs ps hq (by omega) (by omega) (by omega) (by omega) good
  rw [ordinary] at eq
  simpa only [routine,XProg.denote,ProbOracleComp.runWith_sample,denote_eq_run_of_coinFree _ h.2.1,P,s,st,eq,
    ProbComp.eval_pure,PMF.pure_map] using fwdRuns_of_sruns O _ _ cert s rfl

end Foundations.SigChallengeIDDispatchPort
