import Definitions.Def_LatticeAttack_Research_Wall1_SlackCoefficientPartition

set_option autoImplicit true

/-! Actual rank counts bounded by a finite sum over distinct normalized coefficient matrices. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset RawPrefixOccupancy CenteredPrefixOccupancy AffineCoefficientPartition
open scoped Classical

abbrev CoefficientEncoding (h r : ℕ) :=
  (Fin r ↪ Fin h) × (Fin h → Fin r → ZMod 3329)

def admissibleEncodings (h r : ℕ) : Finset (CoefficientEncoding h r) :=
  univ.filter fun p ↦ Function.Injective p.2 ∧ (∀ i, ∑ j, p.2 i j = 1) ∧
    ∀ j, p.2 (p.1 j) = Pi.single j 1

def encodingFamily {h r : ℕ} (p : CoefficientEncoding h r) :=
  (slackRankFamily h r).filter (reconstructs p.1 p.2)

/-- Every actual compatible distinct-input tuple is in this finite coefficient cover. -/
theorem slack_rank_coefficient_cover (h r : ℕ) :
    slackRankFamily h r ⊆ (admissibleEncodings h r).biUnion encodingFamily := by
  intro e he
  obtain ⟨a, c, hi, hn, hb, hc⟩ := slack_rank_exists_reconstruction e he
  exact mem_biUnion.mpr ⟨(a,c), mem_filter.mpr ⟨mem_univ _, hi, hn, hb⟩,
    mem_filter.mpr ⟨he, hc⟩⟩

/-- Exact finite analytic obligation, with actual coverage and all energy factors discharged. -/
theorem slack_rank_count_le_partition_sum (h r : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    (slackCompatibleRankCount h r : ℝ) ≤ Real.exp (h*β*slackRadius^2) *
      ∑ p ∈ admissibleEncodings h r, (partition p.1 p.2 β)^519 := by
  have hc : (slackRankFamily h r).card ≤
      ∑ p ∈ admissibleEncodings h r, (encodingFamily p).card :=
    (card_le_card (slack_rank_coefficient_cover h r)).trans card_biUnion_le
  have hr : (slackCompatibleRankCount h r : ℝ) ≤
      ∑ p ∈ admissibleEncodings h r, ((encodingFamily p).card : ℝ) := by
    exact_mod_cast hc
  apply hr.trans
  calc
    _ ≤ ∑ p ∈ admissibleEncodings h r,
        Real.exp (h*β*slackRadius^2) * (partition p.1 p.2 β)^519 := by
      apply sum_le_sum
      intro p _
      exact slack_fixed_encoding_card_le β hβ p.1 p.2
    _ = _ := by rw [mul_sum]

/-- A uniform scalar bound implies a count bound, with the exact cover size explicit. -/
theorem slack_rank_count_le_uniform_partition (h r : ℕ) (β B : ℝ)
    (hβ : 0 ≤ β) (hB : ∀ p ∈ admissibleEncodings h r, partition p.1 p.2 β ≤ B) :
    (slackCompatibleRankCount h r : ℝ) ≤ Real.exp (h*β*slackRadius^2) *
      (admissibleEncodings h r).card * B^519 := by
  apply (slack_rank_count_le_partition_sum h r β hβ).trans
  have hs : (∑ p ∈ admissibleEncodings h r, (partition p.1 p.2 β)^519) ≤
      (admissibleEncodings h r).card * B^519 := by
    calc
      _ ≤ ∑ _p ∈ admissibleEncodings h r, B^519 := by
        apply sum_le_sum
        intro p hp
        apply pow_le_pow_left₀ _ (hB p hp)
        exact sum_nonneg (fun _ _ ↦ (Real.exp_pos _).le)
      _ = _ := by simp
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_rank_count_le_partition_sum
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_rank_count_le_uniform_partition
