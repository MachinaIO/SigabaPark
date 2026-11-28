import Definitions.Def_LatticeAttack_Research_Wall1_RawFourCircuitParameters

set_option autoImplicit true

/-! Cover all actual raw four-circuits by at most q squared fixed-relation families. -/
set_option maxRecDepth 32768
set_option linter.constructorNameAsVariable false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset ControlledPlane CenteredPrefixOccupancy OrderedFiberTuples FiniteFourRelationBound
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- The actual ordered four-circuit count has the uniform Gaussian upper bound. -/
theorem raw_four_circuits_card_le {k : ℕ} (R β : ℝ) (hβ : 0 < β) :
    ((rawFourCircuits (centeredBall k R)).card : ℝ) ≤
      (3329:ℝ)^2 * Real.exp (4*β*R^2) * (thetaProduct 3329 β)^(400+k) := by
  let P : Finset (ZMod 3329 × ZMod 3329) :=
    univ.filter (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ -1-p.1-p.2 ≠ 0)
  let F (p : ZMod 3329 × ZMod 3329) :=
    (rawFourCircuits (centeredBall k R)).filter (fun e ↦
      ∀ i, satisfies p.1 p.2 (-1-p.1-p.2) 1 (rawQuadrupleCoordinates e i))
  let B := Real.exp (4*β*R^2) * (thetaProduct 3329 β)^(400+k)
  have hcover : rawFourCircuits (centeredBall k R) ⊆ P.biUnion F := by
    intro e he
    obtain ⟨a,b,ha,hb,hc,hr⟩ := raw_four_circuit_exists_parameters _ e he
    exact mem_biUnion.mpr ⟨(a,b), mem_filter.mpr ⟨mem_univ _,ha,hb,hc⟩,
      mem_filter.mpr ⟨he,hr⟩⟩
  have hcard : (rawFourCircuits (centeredBall k R)).card ≤ ∑ p ∈ P, (F p).card :=
    (card_le_card hcover).trans card_biUnion_le
  have hf : ∀ p ∈ P, ((F p).card : ℝ) ≤ B := by
    intro p hp
    have hh := (mem_filter.mp hp).2
    exact raw_quadruple_fixed_parameter_bound R β hβ (F p)
      p.1 p.2 (-1-p.1-p.2) 1 hh.1 hh.2.1 hh.2.2 one_ne_zero
      (fun e he ↦ (mem_filter.mp he).2)
  have hP : (P.card : ℝ) ≤ (3329:ℝ)^2 := by
    have hh := card_le_card (filter_subset (fun p : ZMod 3329 × ZMod 3329 ↦
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ -1-p.1-p.2 ≠ 0) univ)
    norm_num only [card_univ, Fintype.card_prod, ZMod.card] at hh
    exact_mod_cast hh
  have hB : 0 ≤ B := mul_nonneg (Real.exp_pos _).le
    (pow_nonneg (thetaProduct_nonneg _ _) _)
  calc
    _ ≤ ∑ p ∈ P, ((F p).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _p ∈ P, B := sum_le_sum hf
    _ = (P.card : ℝ)*B := by simp
    _ ≤ (3329:ℝ)^2*B := mul_le_mul_of_nonneg_right hP hB
    _ = _ := by dsimp [B]; ring

end SigabaNeo.Wall1.RawPrefixOccupancy
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.raw_four_circuits_card_le
