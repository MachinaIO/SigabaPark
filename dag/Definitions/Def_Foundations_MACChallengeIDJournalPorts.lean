import Definitions.Def_Foundations_MACChallengeIDLocalJournalCost

/-! # Physical insertion and verification lookup on the host journal -/
namespace Foundations.MACChallengeIDJournalPorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (outer)
open MACChallengeIDLocalJournalTape
open MACChallengeIDLocalJournalCost (routine shape)
open VerificationDenyTape (history pair)

private theorem compiled {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (ins : Bool) (B R T : ℕ)
    (q w a w' : W) (hq : q.length≤B) (hw : w.length≤B)
    (eq : (program ins B R T).run (outer q [] w)=outer q a w') :
    Relay.FwdRuns O (routine ops ins B R T) (outer q [] w) (fun u => PMF.pure (outer q a w',u)) := by
  let P := program ins B R T
  let s := outer q [] w
  have bounds := shape ins B R T
  have fits : Fits s (fun _ => B) := by intro i;fin_cases i <;> simp_all [s,outer,Inline.layout]
  have loc := SRuns.lift (ops':=ops) (srunsProg (.prog P) (wf_of_lf _ bounds.1) (fun _ => B))
  have cert := loc.mono (show (XProg.prog P).timeBoundT (fun _ => B)≤RejectionForward.work P.pcount B from
    timeBoundT_le_pcount _ bounds.1 _ (fun _ => le_rfl)) (P':=fun v => v=s) (fun _ e => e ▸ fits)
  simpa only [routine,XProg.denote,ProbOracleComp.runWith_sample,denote_eq_run_of_coinFree _ bounds.2,P,s,eq,
    ProbComp.eval_pure,PMF.pure_map] using fwdRuns_of_sruns O _ _ cert s rfl

theorem insert {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (B R T : ℕ) (base : W)
    (xs : Log) (z : W × W) (hin : (packet base xs).length≤B) (hout : (packet base (xs++[z])).length≤B) :
    Relay.FwdRuns O (routine ops true B R T) (outer (pair z) [] (packet base xs))
      (fun u => PMF.pure (outer (pair z) [] (packet base (xs++[z])),u)) := by
  have hf := hout
  simp only [packet,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,history,List.map_cons,encodeTuple_cons,List.length_append,MultiTapeTM.length_frame] at hf
  have hb := hin
  simp only [packet,List.length_append,MultiTapeTM.length_frame] at hb
  apply compiled O true B R T _ _ _ _ (by omega) hin
  apply insert_run _ _ _ _ _ _ (by omega)
  simp only [List.length_append,MultiTapeTM.length_frame,history];omega

theorem lookup {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (B R T : ℕ) (base : W)
    (xs : Log) (z : W × W) (hin : (packet base xs).length≤B) (hq : (pair z).length≤B)
    (ht : xs.length≤T) (hr : ∀ v∈xs,(pair v).length<R) :
    Relay.FwdRuns O (routine ops false B R T) (outer (pair z) [] (packet base xs))
      (fun u => PMF.pure (outer (pair z) (if z∈xs then [] else [false]) (packet base xs),u)) := by
  apply compiled O false B R T _ _ _ _ hq hin
  simp only [packet,List.length_append,MultiTapeTM.length_frame] at hin
  exact lookup_run B R T base xs z (by omega) (by omega) ht hr

end Foundations.MACChallengeIDJournalPorts
