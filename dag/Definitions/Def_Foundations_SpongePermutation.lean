import Definitions.Def_Foundations_SpongeSampling
import Definitions.Def_Foundations_SpongeTrace

/-! # Switching from a uniform permutation to independent fresh replies -/
namespace Foundations.SpongeSampling
open Cslib Cslib.Probability Cslib.RandomPermutation Cslib.OracleComp
open scoped ENNReal
variable {X T : Type} [Fintype X] [Nonempty X] [DecidableEq X]

def det (π : Equiv.Perm X) : Program X T → T
  | .pure z => z
  | .liftBind q k => det π (k (evalPerm π q))

theorem det_law (π : Equiv.Perm X) (p : Program X T) :
    interpret (fun q => PMF.pure (evalPerm π q)) p = PMF.pure (det π p) := by
  induction p with
  | pure => rfl
  | liftBind q k ih =>
    change ((PMF.pure (evalPerm π q)).bind _) = _
    rw [PMF.pure_bind]; exact ih _

theorem det_clean (π : Equiv.Perm X) (p : Program X T) (c : Cache X) (hc : AgreesWith c π) :
    det π (clean p c) = det π p := by
  induction p generalizing c with
  | pure => rfl
  | liftBind q k ih =>
    simp only [clean,det]
    split
    next x h =>
      have he : evalPerm π q = x := by
        cases q with
        | forward x => exact hc.apply_of_lookup_eq_some h
        | inverse y => exact hc.symm_apply_of_invLookup_eq_some h
      rw [he]; apply ih _ c hc
    next h =>
      simp only [det]
      apply ih
      cases q <;> simp [edge,PermQuery.toCacheEntry,evalPerm,agreesWith_cons,hc]

theorem det_logged (π : Equiv.Perm X) (p : Program X T) (s : List (Entry X)) :
    (det π (logged p s)).1 = det π p := by
  induction p generalizing s with
  | pure => rfl
  | liftBind q k ih => exact ih _ _

open Classical in
noncomputable def indicator {A : Type} (E : Set A) (x : A) := decide (x ∈ E)

theorem event_law {A : Type} (E : Set A) (μ : PMF A) :
    (μ.bind (fun x => PMF.pure (indicator E x))) true = μ.toOuterMeasure E := by
  classical
  change (μ.bind (PMF.pure ∘ indicator E)) true = _
  rw [PMF.bind_pure_comp,← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  congr 1; ext; simp [indicator]

theorem switch (p : Program X T) (Q : ℕ) (hn : IsQueryBounded p Q) (E : Set (T × List (Entry X))) :
    (PMF.uniformOfFintype (Equiv.Perm X)).toOuterMeasure {π | det π (logged (clean p []) []) ∈ E} ≤
      (iid (logged (clean p []) [])).toOuterMeasure E + (Q.choose 2 : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  let program := logged (clean p []) []
  have h := uniformPerm_bind_apply_le_forgetful (logged_budget (clean_budget hn []) [])
      (fun x => PMF.pure (indicator E x)) true
  rw [event_law,event_law,forget_logged _ _ _ (clean_fresh p [])] at h
  simp only [det_law] at h
  change ((PMF.uniformOfFintype (Equiv.Perm X)).bind (PMF.pure ∘ (fun π => det π program))).toOuterMeasure E ≤ _ at h
  rw [PMF.bind_pure_comp,PMF.toOuterMeasure_map_apply] at h
  exact h
end Foundations.SpongeSampling
