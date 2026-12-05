import Definitions.Def_Foundations_Game
import CslibFrontier.Probability.StatisticalDistance.UniformMod
import CslibFrontier.Probability.StatisticalDistance.Event

/-!
# Statistical distance and bounded machines

Boneh–Shoup v0.6, Theorems 3.10–3.13 and Examples 3.2–3.3, pp. 83–87.
The finite PMF metric is half the L1 distance. Taking the positive
point-mass differences gives an event attaining its maximum. A machine
may output an arbitrary word; its designated acceptance word is `[true]`.
-/

namespace Foundations.FiniteDist

open Cslib SigabaNeo
open Cslib.Probability.PMF
open scoped ENNReal

variable {α : Type} [Fintype α]

theorem maximum_event (p q : PMF α) :
    IsGreatest (Set.range (fun S : Set α => |prob p (· ∈ S) - prob q (· ∈ S)|)) (dist p q) := by
  classical
  let S := {x | (q x).toReal < (p x).toReal}
  have he (μ : PMF α) : prob μ (· ∈ S) =
      ∑ x ∈ Finset.univ.filter (fun x => (q x).toReal < (p x).toReal), (μ x).toReal := by
    unfold prob
    rw [toOuterMeasure_toReal_eq_sum_ite,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : (q x).toReal < (p x).toReal <;> simp [S,h]
  constructor
  · refine ⟨S,?_⟩
    dsimp only
    rw [he, he, ← Finset.sum_sub_distrib, ← dist_eq_sum_filter_lt,abs_of_nonneg dist_nonneg]
  · rintro _ ⟨s,rfl⟩
    exact abs_toOuterMeasure_toReal_sub_le_dist p q s

omit [Fintype α] in
theorem encoded_mass (μ : PMF α) (encode : α → List Bool) (A : Machine) :
    ((μ.bind fun a => (A.run (encode a)).map fun w => decide (w = [true])) true).toReal =
      A.acceptProb (μ.map encode) := by
  unfold Machine.acceptProb
  rw [PMF.bind_map, ← PMF.map_bind]
  congr 1
  rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  have he : (fun w : List Bool => decide (w = [true])) ⁻¹' {true} = {[true]} := by
    ext w
    simp
  rw [he, PMF.toOuterMeasure_apply_singleton]
  rfl

theorem machine_bound (p q : PMF α) (encode : α → List Bool) (A : Machine) :
    |A.acceptProb (p.map encode) - A.acceptProb (q.map encode)| ≤ dist p q := by
  let K (a : α) := (A.run (encode a)).map fun w => decide (w = [true])
  have hk (μ : PMF α) : ((μ.bind K) true).toReal = A.acceptProb (μ.map encode) :=
    encoded_mass μ encode A
  rw [← hk, ← hk]
  exact abs_bind_apply_toReal_sub_le_dist p q K true

end Foundations.FiniteDist
