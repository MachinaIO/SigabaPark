import Definitions.Def_Foundations_FSSavedRows
import Definitions.Def_Foundations_FiatShamirROMParallelCCA

/-! # Saved fresh-hash prefixes of the native parallel one-CCA experiment
Record the first legal batch before invoking the decryption handler. Each position
may resume only at a fresh public hash before that batch, using the saved shared
ROM, challenge-ciphertext log, machine continuation and fresh post-query coins.
An overlength, cached or challenge-programmed point cannot be selected as fresh. -/
namespace Foundations.FSCCASaved
open SigabaNeo Cslib ROM FiatShamirROMParallelCCA FSSavedRun
open scoped ENNReal

abbrev Seen := Option (List Word)
abbrev St := Session × Seen

noncomputable def capture (q : Query) (s : St) : Seen :=
  match s.2 with
  | some xs => some xs
  | none => if q.1=1 then legal s.1 q.2 else none

variable (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : Word)

noncomputable def observed (batch : Batch) (q : Query) (s : St) : PMF (Word × St) :=
  (handler h p I b pk batch q s.1).map fun r => (r.1,r.2,capture q s)

theorem projection (batch : Batch) (A : Machine 3) (input : Word) (s : St) :
    (A.runWith (observed h p I b pk batch) input s).map (Prod.map id Prod.fst) =
    A.runWith (handler h p I b pk batch) input s.1 := by
  apply ProbOracleComp.runWith_map_state
  intro q st
  simp only [observed,PMF.map_comp]
  exact PMF.map_id _

def fresh (h : ROM.Params) (q : Query) (s : St) :=
  s.2.isNone && decide (q.1 ≠ 0 ∧ q.1 ≠ 1 ∧ q.2.length ≤ h.maxInput) &&
    (s.1.oracle.table.lookup q.2).isNone

def install (q : Query) (s : St) (c : Word) : St :=
  (⟨s.1.used,s.1.challenges,ROM.program (record true s.1.oracle q.2) q.2 c⟩,s.2)

theorem draw (batch : Batch) (q : Query) (st : St) (hit : fresh h q st=true) :
    observed h p I b pk batch q st = (uniformWord h.outLen).map fun c => (c,install q st c) := by
  obtain ⟨⟨hn,h0,h1,len⟩,miss⟩ := (by simpa only [fresh,Bool.and_eq_true,decide_eq_true_eq,
    Option.isNone_iff_eq_none] using hit : (st.2=none ∧ q.1≠0 ∧ q.1≠1 ∧ q.2.length≤h.maxInput) ∧
    st.1.oracle.table.lookup q.2=none)
  simp [observed,handler,h0,h1,hash_fresh _ _ _ _ len miss,PMF.map_comp,Function.comp_def,install,capture,hn]

def select (readResponse : Word → Word → List Word → Option Word) (q : Query) (_ : St)
    (c : Word) (endState : Word × St) : Option Word := endState.2.2.bind (readResponse q.2 c)

noncomputable def paths (batch : Batch) (readResponse : Word → Word → List Word → Option Word)
    (A : Machine 3) (s : Session) :=
  FSSavedRows.paths (observed h p I b pk batch) (fresh h) (select readResponse) h.outLen A.time
    (A.machine.runOracle A.time (PKE.view p pk)) (s,none)

/-- The saved-prefix hypothesis of parallel extraction is discharged for the native
machine, its actual CCA handler and any deterministic response selection from the legal batch. -/
theorem coupling (batch : Batch) (readResponse : Word → Word → List Word → Option Word)
    (A : Machine 3) (s : Session) (i : Fin A.time) :
    (paths h p I b pk batch readResponse A s).map (fun path => path i) =
    (pause (observed h p I b pk batch) (A.machine.runOracle A.time (PKE.view p pk)) (s,none) i.val).bind
      fun cut => (FSMultiReplay.row h.outLen
        (FSSavedRows.cont (observed h p I b pk batch) (fresh h) install (select readResponse) cut)).map (cut,·) :=
  FSSavedRows.marginal _ _ _ _ _ _ (draw h p I b pk batch) _ _ i

theorem failure (batch : Batch) (readResponse : Word → Word → List Word → Option Word)
    (A : Machine 3) (s : Session) (n : ℕ) :
    (FSReplayFailure.joint h.outLen n (paths h p I b pk batch readResponse A s)
      (fun _ => FSSavedRows.cont (observed h p I b pk batch) (fresh h) install (select readResponse))).toOuterMeasure
        {v | ∃ i, v i=true} ≤ A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ)) :=
  FSSavedRows.failure _ _ _ _ _ _ _ (draw h p I b pk batch) _ _

end Foundations.FSCCASaved
