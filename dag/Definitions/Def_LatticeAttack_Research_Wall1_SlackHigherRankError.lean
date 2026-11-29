import Definitions.Def_LatticeAttack_Research_Wall1_GeneralAbsoluteRankError
import Definitions.Def_LatticeAttack_Research_Wall1_SlackRankDeficientBound

set_option autoImplicit true

/-! Separate the already tiny all-order counting error from the unbounded compatible mass. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset RawPrefixOccupancy CenteredPrefixOccupancy AffineGraphMoments
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 2048 in
theorem slackRankDeficientMass_high_le (h : ℕ) (hlo : 5 ≤ h) (hhi : h ≤ 24) :
    slackRankDeficientMass h ≤ (1 : ℝ)/10^165 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  apply (slackRankDeficientMass_le_numeric n).trans
  have hn : n ≤ 23 := by omega
  have hn0 : 4 ≤ n := by omega
  interval_cases n <;> norm_num

def slackCompatibleDeficientMass (h : ℕ) : ℝ :=
  ∑ e ∈ rawRankDeficientTuples (centeredBall 119 slackRadius) h,
    rankWeight (fun i ↦ rawAffinePoint (e i).val)

theorem slack_all_tuple_abs_rank_error_le (h : ℕ) :
    ∑ e : OrderedFiberTuples.orderedTuples (centeredBall 119 slackRadius) h,
      |rankWeight (fun i ↦ rawAffinePoint (e i).val) - 1/(3329 : ℝ)^(h*400)| ≤
      slackRankDeficientMass h + slackCompatibleDeficientMass h := by
  have hh := sum_rankWeight_abs_error
    (univ : Finset (OrderedFiberTuples.orderedTuples (centeredBall 119 slackRadius) h))
    (fun e i ↦ rawAffinePoint (e i).val)
  simpa only [slackRankDeficientMass, slackCompatibleDeficientMass,
    rawRankDeficientTuples, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm h 400] using hh

theorem slack_all_tuple_abs_rank_error_high_le (h : ℕ) (hlo : 5 ≤ h) (hhi : h ≤ 24) :
    ∑ e : OrderedFiberTuples.orderedTuples (centeredBall 119 slackRadius) h,
      |rankWeight (fun i ↦ rawAffinePoint (e i).val) - 1/(3329 : ℝ)^(h*400)| ≤
      (1 : ℝ)/10^165 + slackCompatibleDeficientMass h :=
  (slack_all_tuple_abs_rank_error_le h).trans
    (add_le_add (slackRankDeficientMass_high_le h hlo hhi) le_rfl)

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slackRankDeficientMass_high_le
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_all_tuple_abs_rank_error_high_le
