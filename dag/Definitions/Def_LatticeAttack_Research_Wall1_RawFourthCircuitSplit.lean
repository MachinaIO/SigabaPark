import Definitions.Def_LatticeAttack_Research_Wall1_RawFourthMomentExact
import Definitions.Def_LatticeAttack_Research_Wall1_RawThirdMomentExact

set_option autoImplicit true

/-! Split compatible rank-three quadruples into triple-supported and genuine four-circuit parts. -/
noncomputable section
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset ControlledPlane AffineGraphMoments OrderedFiberTuples
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- Delete one candidate and retain the order of the remaining three. -/
def deleteTriple {k : ℕ} {T : Finset (Candidate k)} (e : orderedTuples T 4)
    (j : Fin 4) : orderedTuples T 3 := j.succAboveEmb.trans e

/-- Compatible rank-three quadruples with no dependent triple restriction. -/
def rawFourCircuits {k : ℕ} (T : Finset (Candidate k)) : Finset (orderedTuples T 4) :=
  (rawCompatibleRankQuadruples T 3).filter fun e ↦ ∀ j : Fin 4,
    (inputRows (fun i ↦ rawAffinePoint (deleteTriple e j i).val)).rank = 3

/-- Quadruples whose specified deletion leaves a dependent triple. -/
def rawDependentDeletion {k : ℕ} (T : Finset (Candidate k)) (j : Fin 4) :
    Finset (orderedTuples T 4) :=
  (rawCompatibleRankQuadruples T 3).filter fun e ↦
    (inputRows (fun i ↦ rawAffinePoint (deleteTriple e j i).val)).rank ≠ 3

lemma deleteTriple_distinct_inputs {k : ℕ} (T : Finset (Candidate k))
    (e : orderedTuples T 4) (he : e ∈ distinctInputQuadruples T) (j : Fin 4) :
    deleteTriple e j ∈ distinctInputTriples T := by
  have hi := (mem_filter.mp he).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro a b hab
  exact j.succAboveEmb.injective (hi hab)

/-- A dependent triple deletion is a compatible rank-two raw triple. -/
theorem dependent_deleteTriple_mem {k : ℕ} (T : Finset (Candidate k))
    (hin : ∀ z ∈ T, ∀ i, -1664 ≤ z.2 i ∧ z.2 i ≤ 1664)
    (e : orderedTuples T 4) (j : Fin 4) (he : e ∈ rawDependentDeletion T j) :
    deleteTriple e j ∈ compatibleRankTwoTriples T := by
  have hB := (mem_filter.mp he).1
  have hnot := (mem_filter.mp he).2
  have hc := (mem_filter.mp hB).2
  have hd := (mem_filter.mp (mem_filter.mp hB).1).1
  have hdt := deleteTriple_distinct_inputs T e hd j
  have hne := raw_triple_inputs_ne T hin (deleteTriple e j) hdt
  have hr := inputRows_triple_rank_two_or_three
    (fun i ↦ rawAffinePoint (deleteTriple e j i).val) hne
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨hdt, hr.resolve_right hnot⟩, ?_⟩
  intro i
  obtain ⟨v, hv⟩ := hc i
  refine ⟨v, ?_⟩
  ext a
  exact congrFun hv (j.succAbove a)

/-- For a fixed deletion, the retained triple and the removed candidate determine the quadruple. -/
theorem dependent_deletion_card_le {k : ℕ} (T : Finset (Candidate k))
    (hin : ∀ z ∈ T, ∀ i, -1664 ≤ z.2 i ∧ z.2 i ≤ 1664) (j : Fin 4) :
    (rawDependentDeletion T j).card ≤ T.card * (compatibleRankTwoTriples T).card := by
  let code (e : rawDependentDeletion T j) : (compatibleRankTwoTriples T) × T :=
    (⟨deleteTriple e.val j, dependent_deleteTriple_mem T hin e.val j e.property⟩, e.val j)
  have hcode : Function.Injective code := by
    intro e f he
    have hd : deleteTriple e.val j = deleteTriple f.val j :=
      congrArg (fun p : (compatibleRankTwoTriples T) × T ↦ p.1.val) he
    have hj : e.val j = f.val j := congrArg Prod.snd he
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨a, rfl⟩
    · exact hj
    · exact congrArg (fun t : orderedTuples T 3 ↦ t a) hd
  have hcard := Fintype.card_le_of_injective code hcode
  simpa only [Fintype.card_prod, Fintype.card_coe, mul_comm] using hcard

/-- Every compatible rank-three quadruple either contains a rank-two triple or is a four-circuit. -/
theorem compatible_rank_three_quadruples_card_split {k : ℕ} (T : Finset (Candidate k))
    (hin : ∀ z ∈ T, ∀ i, -1664 ≤ z.2 i ∧ z.2 i ≤ 1664) :
    (rawCompatibleRankQuadruples T 3).card ≤
      4 * T.card * (compatibleRankTwoTriples T).card + (rawFourCircuits T).card := by
  have hcover : rawCompatibleRankQuadruples T 3 ⊆
      rawFourCircuits T ∪ (univ : Finset (Fin 4)).biUnion (rawDependentDeletion T) := by
    intro e he
    by_cases hall : ∀ j : Fin 4,
        (inputRows (fun i ↦ rawAffinePoint (deleteTriple e j i).val)).rank = 3
    · exact mem_union_left _ (mem_filter.mpr ⟨he, hall⟩)
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨j, mem_univ _, mem_filter.mpr ⟨he, hj⟩⟩)
  have hc := (card_le_card hcover).trans (card_union_le _ _)
  have hb : ((univ : Finset (Fin 4)).biUnion (rawDependentDeletion T)).card ≤
      4 * (T.card * (compatibleRankTwoTriples T).card) := by
    apply card_biUnion_le.trans
    calc
      (∑ j : Fin 4, (rawDependentDeletion T j).card) ≤
          ∑ _j : Fin 4, T.card * (compatibleRankTwoTriples T).card :=
        sum_le_sum (fun j _ ↦ dependent_deletion_card_le T hin j)
      _ = _ := by simp
  simpa only [mul_assoc, add_comm] using hc.trans (Nat.add_le_add_left hb _)

end SigabaNeo.Wall1.RawPrefixOccupancy
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.dependent_deletion_card_le
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.compatible_rank_three_quadruples_card_split
