import Definitions.Def_LatticeAttack_Research_Wall1_FiveSeriesDefectExpansion

set_option autoImplicit true

/-! Finite defect-tuple expansion prior to Mobius support cancellation. -/
noncomputable section
namespace SigabaNeo.Wall1.FiveSeriesDefectExpansion
open Finset PowerSeries FiveSupportLogPolynomial
open scoped Classical

def defectSubsets (S : Finset (Fin 5)) := S.powerset.filter (fun A ↦ 3 ≤ A.card)

def defectTuples (S : Finset (Fin 5)) (r : ℕ) :=
  Fintype.piFinset (fun _ : Fin r ↦ defectSubsets S)

def tupleDegree {r : ℕ} (a : Fin r → Finset (Fin 5)) : ℕ := ∑ j, (a j).card

def tupleWeight (p : Fin 5 → ℝ) (m : Finset (Fin 5) → ℝ)
    {r : ℕ} (a : Fin r → Finset (Fin 5)) : ℝ := ∏ j, defect p m (a j)

def tupleSupport {r : ℕ} (a : Fin r → Finset (Fin 5)) : Finset (Fin 5) :=
  univ.biUnion a

theorem mem_defectTuples_iff {S : Finset (Fin 5)} {r : ℕ}
    {a : Fin r → Finset (Fin 5)} :
    a ∈ defectTuples S r ↔ (∀ j, 3 ≤ (a j).card) ∧ tupleSupport a ⊆ S := by
  simp only [defectTuples, Fintype.mem_piFinset, defectSubsets, mem_filter,
    mem_powerset, tupleSupport, biUnion_subset_iff_forall_subset, mem_univ, forall_true_left]
  rw [forall_and]
  exact and_comm

/-- A single tuple universe suffices for all subsets of a fixed ambient support. -/
theorem defectTuples_eq_filter (U S : Finset (Fin 5)) (hS : S ⊆ U) (r : ℕ) :
    defectTuples S r = (defectTuples U r).filter (fun a ↦ tupleSupport a ⊆ S) := by
  ext a
  simp only [mem_filter, mem_defectTuples_iff]
  constructor
  · intro h
    exact ⟨⟨h.1, h.2.trans hS⟩, h.2⟩
  · intro h
    exact ⟨h.1.1, h.2⟩

theorem tupleDegree_lower {S : Finset (Fin 5)} {r : ℕ}
    {a : Fin r → Finset (Fin 5)} (ha : a ∈ defectTuples S r) : 3*r ≤ tupleDegree a := by
  have hi (j : Fin r) : 3 ≤ (a j).card :=
    (mem_filter.mp (Fintype.mem_piFinset.mp ha j)).2
  have hh := sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ ↦ hi j)
  simpa [tupleDegree, mul_comm] using hh

theorem defect_pow_tuple_sum (p : Fin 5 → ℝ) (m : Finset (Fin 5) → ℝ)
    (F : PowerSeries ℝ) (S : Finset (Fin 5))
    (hF : ∀ n, coeff n F = supportCoeff p m S n) (r : ℕ) :
    (F - baseline p S)^r = ∑ a ∈ defectTuples S r,
      C (tupleWeight p m a) * X^(tupleDegree a) := by
  rw [defect_polynomial p m F S hF]
  rw [← sum_filter, sum_pow']
  apply sum_congr rfl
  intro a _
  simp only [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, tupleWeight, tupleDegree]

theorem normalized_defect_pow_tuple_sum (p : Fin 5 → ℝ) (m : Finset (Fin 5) → ℝ)
    (F : PowerSeries ℝ) (S : Finset (Fin 5))
    (hF : ∀ n, coeff n F = supportCoeff p m S n) (r : ℕ) :
    ((F - baseline p S) * (baseline p S)⁻¹)^r = ∑ a ∈ defectTuples S r,
      C (tupleWeight p m a) * (X^(tupleDegree a) * ((baseline p S)⁻¹)^r) := by
  rw [mul_pow, defect_pow_tuple_sum p m F S hF r, sum_mul]
  apply sum_congr rfl
  intro a _
  ring

/-- Through degree 24 the exact log difference is a finite sum over defect tuples. -/
theorem coeff_log_defect_tuple_sum (p : Fin 5 → ℝ) (m : Finset (Fin 5) → ℝ)
    (F : PowerSeries ℝ) (S : Finset (Fin 5))
    (hF : ∀ n, coeff n F = supportCoeff p m S n) (n : ℕ) (hn : n ≤ 24) :
    coeff n (logOf F - logOf (baseline p S)) =
      ∑ r ∈ range 9, coeff r (PowerSeries.log ℝ) *
        ∑ a ∈ defectTuples S r, tupleWeight p m a *
          coeff n (X^(tupleDegree a) * ((baseline p S)⁻¹)^r) := by
  rw [coeff_log_defect p m F S hF n hn]
  apply sum_congr rfl
  intro r _
  rw [normalized_defect_pow_tuple_sum p m F S hF r, map_sum]
  simp only [coeff_C_mul]

/-- The fixed ambient tuple form exposes exactly the mandatory-label condition. -/
theorem coeff_log_defect_ambient_tuple_sum (p : Fin 5 → ℝ) (m : Finset (Fin 5) → ℝ)
    (F : PowerSeries ℝ) (U S : Finset (Fin 5)) (hS : S ⊆ U)
    (hF : ∀ n, coeff n F = supportCoeff p m S n) (n : ℕ) (hn : n ≤ 24) :
    coeff n (logOf F - logOf (baseline p S)) =
      ∑ r ∈ range 9, coeff r (PowerSeries.log ℝ) *
        ∑ a ∈ defectTuples U r, if tupleSupport a ⊆ S then
          tupleWeight p m a * coeff n (X^(tupleDegree a) * ((baseline p S)⁻¹)^r)
          else 0 := by
  rw [coeff_log_defect_tuple_sum p m F S hF n hn]
  apply sum_congr rfl
  intro r _
  rw [defectTuples_eq_filter U S hS, sum_filter]

end SigabaNeo.Wall1.FiveSeriesDefectExpansion
#print axioms SigabaNeo.Wall1.FiveSeriesDefectExpansion.coeff_log_defect_tuple_sum

namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset PowerSeries ControlledPlane TerminalProjection TripleHitSeries FiveEventSeriesBridge
open FiveSeriesDefectExpansion
open scoped Classical

/-- Actual-law finite tuple expansion on any subset of the five distinct centered inputs. -/
theorem raw_five_log_defect_tuple_expansion {k : ℕ} (hk : k ≤ 512)
    (T : Finset (Candidate k)) (s : Fin 5 → Fin k → ℤ) (hs : Function.Injective s)
    (hc : ∀ j i, -1664 ≤ s j i ∧ s j i ≤ 1664)
    (S : Finset (Fin 5)) (n : ℕ) (hn : n ≤ 24) :
    let p := fun i ↦ eventProbability (fun x : Sample × Column ↦ inputHit hk T x.1 x.2 (s i))
    let m := jointMoment (fun i (x : Sample × Column) ↦ inputHit hk T x.1 x.2 (s i))
    let F := inputHitSeries hk T (S.image s)
    coeff n (logOf F - logOf (baseline p S)) =
      ∑ r ∈ range 9, coeff r (PowerSeries.log ℝ) *
        ∑ a ∈ defectTuples univ r, if tupleSupport a ⊆ S then
          tupleWeight p m a * coeff n (X^(tupleDegree a) * ((baseline p S)⁻¹)^r)
          else 0 := by
  dsimp only
  apply coeff_log_defect_ambient_tuple_sum _ _ _ univ S (subset_univ S)
  · exact fun j ↦ inputHitSeries_five_coeff hk T s hs hc S j
  · exact hn

end SigabaNeo.Wall1.RawPrefixOccupancy
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.raw_five_log_defect_tuple_expansion
