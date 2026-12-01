import Definitions.Def_Foundations_FSCCASaved

/-! # Secret-key independence of the batch captured in a signed ElGamal replay
Once the batch request has arrived, all of its entries are fixed, even if its
decryption influences later queries. Consequently each saved continuation may
be replayed with a dummy batch answer. -/
namespace Foundations.FSCCAPublicReplay
open Cslib SigabaNeo ROM FSSavedRun FSCCASaved FiatShamirROMParallelCCA

variable (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : Word)

def seen {α} (v : α × St) := v.2.2

theorem fixed {α : Type} (L : Batch) (P : Split.Prog Query Word α) (s : Session) (xs : List Word) :
    (ProbOracleComp.runWith (observed h p I b pk L) P (s,some xs)).map seen = PMF.pure (some xs) := by
  induction P using PFunctor.FreeM.recOn generalizing s with
  | pure a => simp [seen]
  | liftBind q k ih =>
    cases q with
    | inl n => simp only [Split.runWith_liftBind_inl,PMF.map_bind,ih,PMF.bind_const]
    | inr q => simp only [Split.runWith_liftBind_inr,observed,PMF.bind_map,PMF.map_bind,capture,Function.comp_def,ih,PMF.bind_const]

theorem same {α : Type} (L H : Batch) (P : Split.Prog Query Word α) (s : St) :
    (ProbOracleComp.runWith (observed h p I b pk L) P s).map seen =
    (ProbOracleComp.runWith (observed h p I b pk H) P s).map seen := by
  induction P using PFunctor.FreeM.recOn generalizing s with
  | pure a => rfl
  | liftBind q k ih =>
    cases q with
    | inl n => simp only [Split.runWith_liftBind_inl,PMF.map_bind,ih]
    | inr q =>
      obtain ⟨s,cap⟩ := s
      cases cap with
      | some xs => rw [fixed,fixed]
      | none =>
        simp only [Split.runWith_liftBind_inr,observed,PMF.bind_map,PMF.map_bind,Function.comp_def]
        by_cases e0 : q.1=0
        · simp only [handler,e0,if_true,ih]
        · by_cases e1 : q.1=1
          · cases e : legal s q.2 with
            | none => simp only [handler,if_neg e0,if_pos e1,e,ih]
            | some xs =>
              simp only [handler,if_neg e0,if_pos e1,e,PMF.bind_map,Function.comp_def,capture,e1,ite_true,e,fixed,PMF.bind_const]
          · simp only [handler,e0,e1,if_false,ih]

noncomputable def dummy : Batch := fun _ s => PMF.pure ([],s)

theorem replaceBatch (L : Batch) (f : Word → Word → List Word → Option Word)
    (cut : Cut Query St Word) (c : Word) :
    FSSavedRows.cont (observed h p I b pk L) (FSCCASaved.fresh h) FSCCASaved.install (FSCCASaved.select f) cut c =
    FSSavedRows.cont (observed h p I b pk dummy) (FSCCASaved.fresh h) FSCCASaved.install (FSCCASaved.select f) cut c := by
  rcases cut with _ | ⟨q,s,k⟩
  · rfl
  · simp only [FSSavedRows.cont]
    split
    · have eq := congrArg (PMF.map (fun v : Seen => v.bind (f q.2 c))) (same h p I b pk L dummy (k c) (FSCCASaved.install q s c))
      rw [show FSCCASaved.select f q s c = (fun x : Word × St => x.2.2.bind (f q.2 c)) from rfl]
      simpa only [PMF.map_comp,Function.comp_def,seen] using eq
    · rfl

/-- The first run uses the real batch oracle. Every fresh retry uses the dummy batch. -/
theorem failure (L : Batch) (f : Word → Word → List Word → Option Word)
    (A : Machine 3) (s : Session) (n : ℕ) :
    (FSReplayFailure.joint h.outLen n (paths h p I b pk L f A s)
      (fun _ => FSSavedRows.cont (observed h p I b pk dummy) (FSCCASaved.fresh h)
        FSCCASaved.install (FSCCASaved.select f))).toOuterMeasure
      {v | ∃ i, v i=true} ≤ A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ)) := by
  have eq := funext fun cut => funext (replaceBatch h p I b pk L f cut)
  rw [← eq]
  exact FSCCASaved.failure h p I b pk L f A s n

end Foundations.FSCCAPublicReplay
