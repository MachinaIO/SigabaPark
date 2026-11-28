import Definitions.Def_LatticeAttack_Research_Wall1_SlackFourthCounts
import Definitions.Def_LatticeAttack_Research_Wall1_SlackFourthRankTwoBound
import Definitions.Def_LatticeAttack_Research_Wall1_SlackRankDeficientBound
import Definitions.Def_LatticeAttack_Research_Wall1_RawFourthCircuitSplit

set_option autoImplicit true

/-! Fourth-order reduction to compatible four-circuits with a certified error. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset RawPrefixOccupancy CenteredPrefixOccupancy CandidateInputPairs
open scoped Classical

lemma fourth_rank_mass_le {r : ℕ} (hr : r < 4) :
    ((rawRankQuadruples (centeredBall 119 slackRadius) r).card : ℝ) / (3329:ℝ)^1600 ≤
      (1:ℝ)/10^278 := by
  have hc : (rawRankQuadruples (centeredBall 119 slackRadius) r).card ≤
      (rawRankDeficientTuples (centeredBall 119 slackRadius) 4).card := by
    apply card_le_card
    intro e he
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [(mem_filter.mp he).2]
    exact hr
  have h := div_le_div_of_nonneg_right (Nat.cast_le.mpr hc :
    ((rawRankQuadruples (centeredBall 119 slackRadius) r).card : ℝ) ≤ _)
    (by positivity : (0:ℝ) ≤ 3329^1600)
  apply h.trans
  simpa only [slackRankDeficientMass, ← pow_mul] using slackRankDeficientMass_four_le

lemma fourth_extension_errors :
    4*slackMean*slackRankTwoTerm ≤ (1:ℝ)/10^28 ∧
      4*slackMean*slackCompatibleTripleTerm ≤ (1:ℝ)/10^27 := by
  have hm := slackMean_le_upper.trans slackMeanUpper_le_119
  have hm0 : 0 ≤ slackMean := by unfold slackMean; positivity
  have hA := slackRankTwoTerm_le_numeric
  have hA0 := slackRankTwoTerm_nonneg
  have hB : slackCompatibleTripleTerm ≤ (1:ℝ)/10^30 :=
    (slackCompatibleTripleTerm_le_chernoff _ SlackTripleSectionNumeric.beta_pos.le).trans
      slackTripleChernoffBound_le_numeric
  have hB0 : 0 ≤ slackCompatibleTripleTerm := by unfold slackCompatibleTripleTerm; positivity
  constructor
  · calc
      _ ≤ 4*119*((5:ℝ)/10^292) := by gcongr
      _ ≤ _ := by set_option exponentiation.threshold 1024 in norm_num
  · calc
      _ ≤ 4*119*((1:ℝ)/10^30) := by gcongr
      _ ≤ _ := by norm_num

/-- All terms except compatible rank-three quadruples are numerically controlled. -/
theorem actualFactorialCumulant_four_le_rank_three :
    |actualFactorialCumulant 4| ≤
      ((rawCompatibleRankQuadruples (centeredBall 119 slackRadius) 3).card : ℝ) /
        (3329:ℝ)^1200 + (1:ℝ)/10^26 := by
  let T := centeredBall 119 slackRadius
  let d : ℝ := 6*(inputFourthSum T Prod.snd : ℝ)/(3329:ℝ)^1600
  let a2 : ℝ := (rawRankQuadruples T 2).card/(3329:ℝ)^1600
  let a3 : ℝ := (rawRankQuadruples T 3).card/(3329:ℝ)^1600
  let b2 : ℝ := (rawCompatibleRankQuadruples T 2).card/(3329:ℝ)^800
  let b3 : ℝ := (rawCompatibleRankQuadruples T 3).card/(3329:ℝ)^1200
  have he : actualFactorialCumulant 4 = -d-a2-a3+4*slackMean*slackRankTwoTerm +
      b3-4*slackMean*slackCompatibleTripleTerm+b2 := by
    rw [actualFactorialCumulant_four_counts]
    dsimp only [d,a2,a3,b2,b3,T]
    unfold slackMean slackRankTwoTerm slackCompatibleTripleTerm
    have h1200 : (3329:ℝ)^1200 = ((3329:ℝ)^400)^3 := by rw [← pow_mul]
    have h1600 : (3329:ℝ)^1600 = ((3329:ℝ)^400)^4 := by rw [← pow_mul]
    have h800 : (3329:ℝ)^800 = ((3329:ℝ)^400)^2 := by rw [← pow_mul]
    rw [h1200,h1600,h800]
    have hQ : (3329:ℝ)^400 ≠ 0 := pow_ne_zero _ (by norm_num)
    generalize (3329:ℝ)^400 = Q at *
    field_simp
    ring
  have hd : d ≤ (1:ℝ)/10^28 := fourth_diagonal_term_le_numeric.trans (by
    set_option exponentiation.threshold 1024 in norm_num)
  have ha2 : a2 ≤ (1:ℝ)/10^28 := (fourth_rank_mass_le (r:=2) (by omega)).trans (by
    set_option exponentiation.threshold 1024 in norm_num)
  have ha3 : a3 ≤ (1:ℝ)/10^28 := (fourth_rank_mass_le (r:=3) (by omega)).trans (by
    set_option exponentiation.threshold 1024 in norm_num)
  have hb2 : b2 ≤ (4:ℝ)/10^27 := fourth_rank_two_le_numeric
  have hn : 0 ≤ d ∧ 0 ≤ a2 ∧ 0 ≤ a3 ∧ 0 ≤ b2 ∧ 0 ≤ b3 := by
    dsimp [d,a2,a3,b2,b3]
    exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  have hm0 : 0 ≤ slackMean := by unfold slackMean; positivity
  have hA0 := slackRankTwoTerm_nonneg
  have hB0 : 0 ≤ slackCompatibleTripleTerm := by unfold slackCompatibleTripleTerm; positivity
  have hExt := fourth_extension_errors
  change |actualFactorialCumulant 4| ≤ b3 + _
  rw [abs_le]
  constructor <;> nlinarith

/-- A finite four-circuit count is the remaining fourth-order geometric obligation. -/
theorem actualFactorialCumulant_four_le_circuits :
    |actualFactorialCumulant 4| ≤
      ((rawFourCircuits (centeredBall 119 slackRadius)).card : ℝ)/(3329:ℝ)^1200 +
        (2:ℝ)/10^26 := by
  have hc := compatible_rank_three_quadruples_card_split (centeredBall 119 slackRadius)
    (fun z hz ↦ ((mem_centeredBall slackRadius z).mp hz).2.1)
  have hr : ((rawCompatibleRankQuadruples (centeredBall 119 slackRadius) 3).card : ℝ) ≤
      4*(centeredBall 119 slackRadius).card*(compatibleRankTwoTriples
        (centeredBall 119 slackRadius)).card + (rawFourCircuits (centeredBall 119 slackRadius)).card := by
    exact_mod_cast hc
  have hd := div_le_div_of_nonneg_right hr (by positivity : (0:ℝ) ≤ 3329^1200)
  have he : (4*(centeredBall 119 slackRadius).card*(compatibleRankTwoTriples
      (centeredBall 119 slackRadius)).card + (rawFourCircuits (centeredBall 119 slackRadius)).card : ℝ) /
      (3329:ℝ)^1200 = 4*slackMean*slackCompatibleTripleTerm +
      (rawFourCircuits (centeredBall 119 slackRadius)).card/(3329:ℝ)^1200 := by
    unfold slackMean slackCompatibleTripleTerm
    have hp : (3329:ℝ)^1200 = (3329:ℝ)^400 * (3329:ℝ)^800 := by rw [← pow_add]
    rw [hp]
    field_simp
  rw [he] at hd
  have h := actualFactorialCumulant_four_le_rank_three
  have hx := fourth_extension_errors.2
  linarith

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.actualFactorialCumulant_four_le_circuits
