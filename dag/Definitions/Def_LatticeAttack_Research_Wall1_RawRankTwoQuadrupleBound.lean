import Definitions.Def_LatticeAttack_Research_Wall1_RawFourthMomentExact
import Definitions.Def_LatticeAttack_Research_Wall1_RawCompatibleLine
import Definitions.Def_LatticeAttack_Research_Wall1_AffineRankTwoLine

set_option autoImplicit true

/-! A compatible rank-two quadruple is a compatible triple plus one affine parameter. -/
noncomputable section
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset ControlledPlane QaryMembership AffineGraphMoments OrderedFiberTuples
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- Retain the first three candidates of an ordered quadruple. -/
def firstTriple {k : ℕ} {T : Finset (Candidate k)} (e : orderedTuples T 4) :
    orderedTuples T 3 := Fin.castSuccEmb.trans e

lemma firstTriple_points {k : ℕ} {T : Finset (Candidate k)} (e : orderedTuples T 4) :
    (fun i ↦ rawAffinePoint (firstTriple e i).val) =
      ![rawAffinePoint (e 0).val, rawAffinePoint (e 1).val, rawAffinePoint (e 2).val] := by
  funext i
  fin_cases i <;> rfl

/-- The first triple of a compatible rank-two quadruple is again compatible of rank two. -/
theorem firstTriple_mem_compatible {k : ℕ} (T : Finset (Candidate k))
    (hin : ∀ z ∈ T, ∀ i, -1664 ≤ z.2 i ∧ z.2 i ≤ 1664)
    (e : orderedTuples T 4) (he : e ∈ rawCompatibleRankQuadruples T 2) :
    firstTriple e ∈ compatibleRankTwoTriples T := by
  have hc := (mem_filter.mp he).2
  have hr := (mem_filter.mp (mem_filter.mp he).1).2
  have hd := (mem_filter.mp (mem_filter.mp he).1).1
  have hi := (mem_filter.mp hd).2
  apply mem_filter.mpr
  constructor
  · apply mem_filter.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      intro a b hab
      exact Fin.castSuccEmb.injective (hi hab)
    · rw [firstTriple_points]
      exact inputRows_restrict_three_rank_two (fun i ↦ rawAffinePoint (e i).val)
        hr 0 1 2 (raw_quadruple_inputs_ne T hin e hd)
  · rw [firstTriple_points]
    exact compatible_restrict_three (fun i ↦ rawAffinePoint (e i).val) hc 0 1 2

/-- Centered representatives make the affine extension parameter determine the fourth candidate. -/
theorem compatible_rank_two_quadruples_card_le {k : ℕ} (T : Finset (Candidate k))
    (hout : ∀ z ∈ T, ∀ i, -1664 ≤ z.1 i ∧ z.1 i ≤ 1664)
    (hin : ∀ z ∈ T, ∀ i, -1664 ≤ z.2 i ∧ z.2 i ≤ 1664) :
    (rawCompatibleRankQuadruples T 2).card ≤ 3329 * (compatibleRankTwoTriples T).card := by
  have hex : ∀ e : rawCompatibleRankQuadruples T 2, ∃ t : ZMod 3329,
      (rawAffinePoint (e.val 3).val).2 =
        (1-t) • (rawAffinePoint (e.val 0).val).2 + t • (rawAffinePoint (e.val 1).val).2 ∧
      (rawAffinePoint (e.val 3).val).1 =
        (1-t) • (rawAffinePoint (e.val 0).val).1 + t • (rawAffinePoint (e.val 1).val).1 := by
    intro e
    have hc := (mem_filter.mp e.property).2
    have hr := (mem_filter.mp (mem_filter.mp e.property).1).2
    have hd := (mem_filter.mp (mem_filter.mp e.property).1).1
    exact rank_two_compatible_affine_line (fun i ↦ rawAffinePoint (e.val i).val)
      hr 0 1 (raw_quadruple_inputs_ne T hin e.val hd) hc 3
  choose parameter hparameter using hex
  let code (e : rawCompatibleRankQuadruples T 2) :
      (compatibleRankTwoTriples T) × ZMod 3329 :=
    (⟨firstTriple e.val, firstTriple_mem_compatible T hin e.val e.property⟩, parameter e)
  have hcode : Function.Injective code := by
    intro e f he
    have hfirst : firstTriple e.val = firstTriple f.val :=
      congrArg (fun p : (compatibleRankTwoTriples T) × ZMod 3329 ↦ p.1.val) he
    have hp : parameter e = parameter f := congrArg Prod.snd he
    have h0 : e.val 0 = f.val 0 := congrArg (fun t : orderedTuples T 3 ↦ t 0) hfirst
    have h1 : e.val 1 = f.val 1 := congrArg (fun t : orderedTuples T 3 ↦ t 1) hfirst
    have h2 : e.val 2 = f.val 2 := congrArg (fun t : orderedTuples T 3 ↦ t 2) hfirst
    have hei := (hparameter e).1
    have heo := (hparameter e).2
    rw [hp, h0, h1] at hei heo
    have h3 : e.val 3 = f.val 3 := by
      apply Subtype.ext
      apply Prod.ext
      · exact centered_reduce_injective _ _ (hout _ (e.val 3).property)
          (hout _ (f.val 3).property) (heo.trans (hparameter f).2.symm)
      · exact centered_reduce_injective _ _ (hin _ (e.val 3).property)
          (hin _ (f.val 3).property) (hei.trans (hparameter f).1.symm)
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    fin_cases i <;> assumption
  have hcard := Fintype.card_le_of_injective code hcode
  simpa only [Fintype.card_prod, Fintype.card_coe, ZMod.card, mul_comm] using hcard

end SigabaNeo.Wall1.RawPrefixOccupancy
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.compatible_rank_two_quadruples_card_le
