import Definitions.Def_LatticeAttack_Research_Wall1_AffineFourCircuitRelation
import Definitions.Def_LatticeAttack_Research_Wall1_RawFourthCircuitSplit
import Definitions.Def_LatticeAttack_Research_Wall1_RawQuadrupleChernoff

set_option autoImplicit true

/-! Full-support two-parameter relations for actual raw four-circuits. -/
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset ControlledPlane AffineGraphMoments OrderedFiberTuples
open FiniteFourRelationBound QaryMembership
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- Every raw four-circuit has a full-support relation with coefficients a,b,-1-a-b,1. -/
theorem raw_four_circuit_exists_parameters {k : ℕ} (T : Finset (Candidate k))
    (e : orderedTuples T 4) (he : e ∈ rawFourCircuits T) :
    ∃ a b : ZMod 3329, a ≠ 0 ∧ b ≠ 0 ∧ -1-a-b ≠ 0 ∧
      ∀ i, satisfies a b (-1-a-b) 1 (rawQuadrupleCoordinates e i) := by
  let z := fun i ↦ rawAffinePoint (e i).val
  have hB := (mem_filter.mp he).1
  have hdel0 := (mem_filter.mp he).2
  have hr := (mem_filter.mp (mem_filter.mp hB).1).2
  have hc := (mem_filter.mp hB).2
  have hdel : ∀ j : Fin 4, ((inputRows z).submatrix j.succAbove id).rank = 3 := by
    intro j
    have hm : (inputRows z).submatrix j.succAbove id =
        inputRows (fun i ↦ rawAffinePoint (deleteTriple e j i).val) := by
      ext i l
      rfl
    rw [hm]
    exact hdel0 j
  obtain ⟨c, hlast, hne, hsum, hin, hout⟩ := four_circuit_normalized_relation z hr hdel hc
  have hc2 : c 2 = -1-c 0-c 1 := by
    simp [Fin.sum_univ_succ, hlast] at hsum
    linear_combination hsum
  refine ⟨c 0, c 1, hne 0, hne 1, ?_, ?_⟩
  · rw [← hc2]
    exact hne 2
  · intro i
    have hfull : (∑ j : Fin 4, c j * (rawFullVector (e j).val i : ZMod 3329)) = 0 := by
      refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) i
      · simpa only [z, rawAffinePoint, reduce, rawFullVector, Fin.append_left] using hout l
      · simpa only [z, rawAffinePoint, reduce, rawFullVector, Fin.append_right] using hin l
    simpa [satisfies, rawQuadrupleCoordinates, Fin.sum_univ_succ, hc2, hlast, add_assoc]
      using hfull

end SigabaNeo.Wall1.RawPrefixOccupancy
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.raw_four_circuit_exists_parameters
