import Definitions.Def_Foundations_ThresholdSigKeyAverage
import Definitions.Def_Foundations_ThresholdDecEmbeddedGap
import Mathlib.Data.Set.Finite.List

/-! # Fixing auxiliary server keys independently of the ordinary challenger -/
namespace Foundations.ThresholdAuxiliaryKeys
open SigabaNeo Cslib GenericThresholdSig
abbrev Pair := List Key × List Key

noncomputable def sample (μ : PMF Key) (l r : ℕ) : PMF Pair :=
  (iid μ l).bind (fun pre => (iid μ r).map (fun post => (pre,post)))

theorem valid (μ : PMF Key) (l r : ℕ) (x : Pair) :
    x ∈ (sample μ l r).support ↔ x.1 ∈ (iid μ l).support ∧ x.2 ∈ (iid μ r).support := by
  obtain ⟨pre,post⟩ := x
  simp [sample,PMF.mem_support_bind_iff,PMF.mem_support_map_iff]
  aesop

theorem bind {α : Type} (μ : PMF Key) (l r : ℕ) (f : Pair → PMF α) :
    (sample μ l r).bind f = (iid μ l).bind (fun pre => (iid μ r).bind (fun post => f (pre,post))) := by
  simp only [sample,PMF.bind_bind,PMF.bind_map];rfl

theorem finite_keys (μ : PMF Key) (B : ℕ)
    (bounded : ∀ z ∈ μ.support,z.1.length ≤ B ∧ z.2.length ≤ B) : μ.support.Finite :=
  ((List.finite_length_le Bool B).prod (List.finite_length_le Bool B)).subset bounded

theorem finite_iid (μ : PMF Key) (fin : μ.support.Finite) (n : ℕ) : (iid μ n).support.Finite := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    apply ((fin.prod ih).image (fun z : Key × List Key => z.1::z.2)).subset
    intro ks h
    obtain ⟨z,hz,h⟩ := (PMF.mem_support_bind_iff ..).mp h
    obtain ⟨xs,hxs,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    exact ⟨(z,xs),⟨hz,hxs⟩,rfl⟩

theorem finite_sample (μ : PMF Key) (fin : μ.support.Finite) (l r : ℕ) : (sample μ l r).support.Finite :=
  ((finite_iid μ fin l).prod (finite_iid μ fin r)).subset (fun x hx => (valid μ l r x).mp hx)

theorem fix_gap {α : Type} (μ : PMF α) (fin : μ.support.Finite) (f g : α → PMF Bool) :
    ∃ x ∈ μ.support, |prob (μ.bind f) (·=true)-prob (μ.bind g) (·=true)| ≤
      |prob (f x) (·=true)-prob (g x) (·=true)| := by
  classical
  let score := fun x => |prob (f x) (·=true)-prob (g x) (·=true)|
  obtain ⟨x,hx,best⟩ := fin.toFinset.exists_max_image score (by simpa using μ.support_nonempty)
  refine ⟨x,by simpa using hx,CSKit.abs_outer_bind_sub_le μ f g {true} ?_⟩
  intro y hy
  exact best y (by simpa using hy)

theorem fix_win {α : Type} (μ : PMF α) (fin : μ.support.Finite) (f : α → PMF Bool) :
    ∃ x ∈ μ.support, prob (μ.bind f) (·=true) ≤ prob (f x) (·=true) := by
  obtain ⟨x,hx,h⟩ := fix_gap μ fin f (fun _ => PMF.pure false)
  have no : prob (PMF.pure false) (·=true)=0 := by
    simp [prob,PMF.toOuterMeasure_pure_apply,Set.indicator]
  simp only [PMF.bind_const,no,sub_zero,abs_of_nonneg (show 0 ≤ prob _ _ from ENNReal.toReal_nonneg)] at h
  exact ⟨x,hx,h⟩

end Foundations.ThresholdAuxiliaryKeys
