import Definitions.Def_Foundations_CramerShoup_Kit
import Definitions.Def_Foundations_PRFMAC_Machines

/-! # Comparing adaptive transcripts after discarding corrupt-target branches

Answers may differ on a query that aborts. Future queries on such a branch
are unrestricted provided the state stays aborted. All surviving outputs and
projected states have exactly their original joint law.
-/
namespace Foundations.ThresholdOracleProjection
open SigabaNeo Cslib
abbrev Word := List Bool
variable {Q S V α : Type}

def observe (f : S → Option V) (r : α × S) : Option (α × V) := (f r.2).map (fun z => (r.1,z))

theorem dead_run (R : Q → StateT (Option V) PMF Word)
    (dead : ∀ q r, r ∈ (R q none).support → r.2=none)
    (P : ProbOracleComp (fun _ : Q => Word) α) :
    (ProbOracleComp.runWith R P none).map (observe id) = PMF.pure none := by
  apply Glue.map_eq_pure_of_support
  intro r hr
  have h := ProbOracleComp.runWith_invariant R (· = none)
    (fun q s hs a z hy => dead q (a,z) (hs ▸ hy)) P none rfl r.1 r.2 hr
  simp only [observe,id_eq,h,Option.map_none]

theorem adaptive (O : Q → StateT S PMF Word) (R : Q → StateT (Option V) PMF Word)
    (f : S → Option V) (valid : S → Prop)
    (keep : ∀ q s, valid s → ∀ y ∈ (O q s).support, valid y.2)
    (dead : ∀ q r, r ∈ (R q none).support → r.2=none)
    (step : ∀ q s, valid s → (O q s).map (observe f) = (R q (f s)).map (observe id))
    (P : ProbOracleComp (fun _ : Q => Word) α) :
    ∀ s, valid s → (ProbOracleComp.runWith O P s).map (observe f) =
      (ProbOracleComp.runWith R P (f s)).map (observe id) := by
  induction P using ProbOracleComp.induction with
  | pure a => intro s _; simp [observe]
  | sample_bind n cont ih =>
    intro s hs
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind]
    exact congrArg _ (funext fun i => ih i s hs)
  | query_bind q cont ih =>
    intro s hs
    let next : Option (Word × V) → PMF (Option (α × V)) := fun z => match z with
      | none => PMF.pure none
      | some (w,v) => (ProbOracleComp.runWith R (cont w) (some v)).map (observe id)
    have recover (w : Word) (v : Option V) :
        (ProbOracleComp.runWith R (cont w) v).map (observe id) = next (observe id (w,v)) := by
      cases v with
      | none => exact dead_run R dead _
      | some v => rfl
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.map_bind]
    calc
      _ = ((O q s).map (observe f)).bind next := by
        rw [PMF.bind_map]
        apply Probability.PMF.bind_congr_on_support
        intro y hy
        exact (ih y.1 y.2 (keep q s hs y hy)).trans (recover y.1 (f y.2))
      _ = ((R q (f s)).map (observe id)).bind next := by rw [step q s hs]
      _ = _ := by
        rw [PMF.bind_map]
        apply congrArg
        funext y
        exact (recover y.1 y.2).symm

end Foundations.ThresholdOracleProjection
