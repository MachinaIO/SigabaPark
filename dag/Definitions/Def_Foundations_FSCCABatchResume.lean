import Definitions.Def_Foundations_FSElGamalPublicBatch

/-! # Resuming the full parallel-CCA output from the public batch prefix
The suspended record retains the actual list, shared ROM state, pre-batch
frames and live continuation. The terminal case retains the original output.
After the first legal batch, the remaining machine can run using public
encryption and hashing alone. -/
namespace Foundations.FSCCABatchResume
open Cslib SigabaNeo ROM FSSavedRun FSCCASaved FSCCAFirstBatch FiatShamirROMParallelCCA
abbrev Prog (α : Type) := Split.Prog Query Word α
abbrev Frames (α : Type) := List (Frame Query St α)
abbrev Halt (α : Type) := (α × Session) ⊕ (List Word × Session × (Word → Prog α))
variable (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : Word)
variable {α : Type}
noncomputable def pause : Prog α → Session → PMF (Halt α × Frames α)
  | .pure x,s => PMF.pure (.inl (x,s),[])
  | .liftBind (.inl n) k,s => (ProbComp.unifOracle n).bind fun r => pause (k r) s
  | .liftBind (.inr q) k,s => match capture q (s,none) with
    | some xs => PMF.pure (.inr (xs,s,k),[])
    | none => (handler h p I b pk FSCCAPublicReplay.dummy q s).bind fun r =>
        (pause (k r.1) r.2).map fun z => (z.1,((q,(s,none),k),r.1)::z.2)

def logOf (r : Halt α × Frames α) : Log α :=
  (match r.1 with | .inl _ => none | .inr e => some e.1,r.2)

theorem prefixLaw (P : Prog α) (s : Session) :
    (pause h p I b pk P s).map logOf=stop h p I b pk P s := by
  induction P using PFunctor.FreeM.recOn generalizing s with
  | pure _ => simp [pause,stop,logOf]
  | liftBind a k ih =>
    cases a with
    | inl n => simp [pause,stop,PMF.map_bind,ih]
    | inr q =>
      simp only [pause,stop];cases e : capture q (s,none) with
      | some xs => simp [logOf]
      | none =>
        rw [PMF.map_bind];apply congrArg (PMF.bind _);funext r
        rw [←ih,PMF.map_comp,PMF.map_comp];rfl

theorem after (L : Batch) (P : Prog α) (s : Session) (used : s.used=true) :
    ProbOracleComp.runWith (handler h p I b pk L) P s =
    ProbOracleComp.runWith (handler h p I b pk FSCCAPublicReplay.dummy) P s := by
  induction P using PFunctor.FreeM.recOn generalizing s with
  | pure _ => rfl
  | liftBind a k ih =>
    cases a with
    | inl n => rw [Split.runWith_liftBind_inl,Split.runWith_liftBind_inl];apply congrArg (PMF.bind _);funext v;exact ih v s used
    | inr q =>
      simp only [Split.runWith_liftBind_inr,handler]
      split
      · simp only [PMF.bind_map];apply congrArg (PMF.bind _);funext r;exact ih _ _ used
      · split
        · simp only [legal,used,ite_true,PMF.pure_bind];exact ih _ _ used
        · simp only [PMF.bind_map];apply congrArg (PMF.bind _);funext r;exact ih _ _ used

noncomputable def finish (batch : Frames α → List Word → ROM.Game Word) (r : Halt α × Frames α) : PMF (α × Session) :=
  match r.1 with
  | .inl v => PMF.pure v
  | .inr (xs,s,k) => (batch r.2 xs s.oracle).bind fun a =>
      ProbOracleComp.runWith (handler h p I b pk FSCCAPublicReplay.dummy) (k a.1) ⟨true,s.challenges,a.2⟩

theorem full (L : Batch) (P : Prog α) (s : Session) :
    (pause h p I b pk P s).bind (finish h p I b pk (fun _ => L))=
      ProbOracleComp.runWith (handler h p I b pk L) P s := by
  induction P using PFunctor.FreeM.recOn generalizing s with
  | pure _ => simp [pause,finish,ProbOracleComp.runWith_pure]
  | liftBind a k ih =>
    cases a with
    | inl n => simp only [pause,PMF.bind_bind,Split.runWith_liftBind_inl,ih]
    | inr q =>
      rw [pause,Split.runWith_liftBind_inr]
      cases cap : capture q (s,none) with
      | some xs =>
        have op : q.1=1 := by by_contra e;simp [capture,e] at cap
        have nq : q.1≠0 := by omega
        have eq : legal s q.2=some xs := by simpa [capture,op] using cap
        simp only [PMF.pure_bind,finish,handler,if_neg nq,if_pos op,eq,PMF.bind_map]
        apply congrArg (PMF.bind _);funext r;exact (after h p I b pk L _ _ rfl).symm
      | none =>
        have same : handler h p I b pk L q s=handler h p I b pk FSCCAPublicReplay.dummy q s := by
          by_cases e : q.1=1
          · have bad : legal s q.2=none := by simpa [capture,e] using cap
            simp [handler,e,bad]
          · simp [handler,e]
        rw [same,PMF.bind_bind];apply congrArg (PMF.bind _);funext r
        rw [PMF.bind_map,← ih];rfl
end Foundations.FSCCABatchResume
