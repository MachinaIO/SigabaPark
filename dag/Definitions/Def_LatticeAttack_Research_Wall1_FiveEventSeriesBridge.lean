import Definitions.Def_LatticeAttack_Research_Wall1_GeneralHitSeriesCoefficients
import Definitions.Def_LatticeAttack_Research_Wall1_FiveSupportLogPolynomial
import Definitions.Def_LatticeAttack_Research_Wall1_RankAdditiveLogSupport

set_option autoImplicit true

/-! Instantiating the five-support coefficient model with actual finite-law event probabilities. -/
noncomputable section
namespace SigabaNeo.Wall1.FiveEventSeriesBridge
open Finset PowerSeries RankAdditiveSeries AffineGraphMoments TripleHitSeries
open GeneralHitSeriesCoefficients FiveSupportLogPolynomial
open scoped Classical
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

def jointMoment (P : Fin 5 → Ω → Prop) (S : Finset (Fin 5)) : ℝ :=
  eventProbability (fun x ↦ ∀ i ∈ S, P i x)

def eventSeries (P : Fin 5 → Ω → Prop) (S : Finset (Fin 5)) : PowerSeries ℝ :=
  seriesAverage (fun x ↦ ∏ i ∈ S, if P i x then (1+X : PowerSeries ℝ) else 1)

/-- Only pairs are assumed independent; all higher joint moments remain the actual probabilities. -/
theorem jointMoment_eq_subsetMoment (P : Fin 5 → Ω → Prop)
    (hpair : ∀ i j, i ≠ j → eventProbability (fun x ↦ P i x ∧ P j x) =
      eventProbability (P i) * eventProbability (P j)) (A : Finset (Fin 5)) :
    jointMoment P A = subsetMoment (fun i ↦ eventProbability (P i)) (jointMoment P) A := by
  unfold subsetMoment
  split_ifs with hA
  · have hc : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
    rcases hc with hc | hc | hc
    · have he : A = ∅ := card_eq_zero.mp hc
      subst A
      have hn : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp [jointMoment, eventProbability, average, hn]
    · obtain ⟨i, rfl⟩ := card_eq_one.mp hc
      simp [jointMoment]
    · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hc
      simpa [jointMoment, hij] using hpair i j hij
  · rfl

/-- The actual event series has exactly the coefficient sequence used in the five-support identity. -/
theorem eventSeries_coeff (P : Fin 5 → Ω → Prop)
    (hpair : ∀ i j, i ≠ j → eventProbability (fun x ↦ P i x ∧ P j x) =
      eventProbability (P i) * eventProbability (P j)) (S : Finset (Fin 5)) (n : ℕ) :
    coeff n (eventSeries P S) =
      supportCoeff (fun i ↦ eventProbability (P i)) (jointMoment P) S n := by
  rw [eventSeries, coeff_hit_series]
  unfold supportCoeff
  apply sum_congr rfl
  intro A _
  by_cases hn : A.card = n
  · simp only [hn, ite_true]
    exact jointMoment_eq_subsetMoment P hpair A
  · simp only [hn, ite_false]

theorem eventSeries_constant (P : Fin 5 → Ω → Prop) (S : Finset (Fin 5)) :
    constantCoeff (eventSeries P S) = 1 := by
  apply RankAdditiveLogSupport.constantCoeff_seriesAverage_one
  intro x
  simp only [map_prod]
  apply prod_eq_one
  intro i _
  split_ifs <;> simp

end SigabaNeo.Wall1.FiveEventSeriesBridge
#print axioms SigabaNeo.Wall1.FiveEventSeriesBridge.eventSeries_coeff
