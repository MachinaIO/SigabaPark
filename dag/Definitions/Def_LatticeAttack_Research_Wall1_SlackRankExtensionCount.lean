import Definitions.Def_LatticeAttack_Research_Wall1_RawExtensionTupleCount
import Definitions.Def_LatticeAttack_Research_Wall1_CompatibleRankSpectrum

set_option autoImplicit true

/-! Dimension-sensitive extension recurrence for the actual slack rank spectrum. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset RawPrefixOccupancy CenteredPrefixOccupancy AffineGraphMoments
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

def slackRankFamily (h r : ℕ) := (slackDistinctInputTuples h).filter fun e ↦
  (inputRows (fun i ↦ rawAffinePoint (e i).val)).rank = r ∧
    ∀ l, outputRows (fun i ↦ rawAffinePoint (e i).val) l ∈
      LinearMap.range (inputRows (fun i ↦ rawAffinePoint (e i).val)).mulVecLin

/-- A dependent rank-r tuple can be counted using a shorter rank-r tuple and an extension. -/
theorem slack_rank_count_extension (h r : ℕ) (hh : 0 < h) (hr : r < h+1) :
    slackCompatibleRankCount (h+1) r ≤
      (h+1) * slackCompatibleRankCount h r * 3329^(r-1) := by
  change (slackRankFamily (h+1) r).card ≤
    (h+1) * (slackRankFamily h r).card * 3329^(r-1)
  apply tuple_card_le_extensions (centeredBall 119 slackRadius)
    (fun z hz ↦ (rawFullVector_centered_energy z hz).1) hh
  · intro d hd
    exact (mem_filter.mp hd).2.1
  · intro e he
    obtain ⟨hd, her, hc⟩ := mem_filter.mp he
    let z := fun i ↦ (e i).val
    change (inputRows (fun i ↦ rawAffinePoint (z i))).rank = r at her
    obtain ⟨j, hdel, hm⟩ := exists_raw_counted_deletion (centeredBall 119 slackRadius) z
      (fun i ↦ (e i).property) (by omega) hc
    refine ⟨j, mem_filter.mpr ⟨?_, hdel.trans her,
      compatible_delete (fun i ↦ rawAffinePoint (z i)) j hc⟩, hm⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have hinj := (mem_filter.mp hd).2
    intro a b hab
    exact j.succAboveEmb.injective (hinj hab)

/-- Normalizing by the rank weight preserves the same extension factor. -/
theorem slack_rank_mass_extension (h r : ℕ) (hh : 0 < h) (hr : r < h+1) :
    (slackCompatibleRankCount (h+1) r : ℝ)/(3329 : ℝ)^(r*400) ≤
      (h+1 : ℕ) * (3329 : ℝ)^(r-1) *
        ((slackCompatibleRankCount h r : ℝ)/(3329 : ℝ)^(r*400)) := by
  have hc := slack_rank_count_extension h r hh hr
  have hcr : (slackCompatibleRankCount (h+1) r : ℝ) ≤
      (h+1 : ℕ) * (slackCompatibleRankCount h r : ℝ) * (3329 : ℝ)^(r-1) := by
    exact_mod_cast hc
  have hd := div_le_div_of_nonneg_right hcr (by positivity : (0 : ℝ) ≤ 3329^(r*400))
  convert hd using 1 <;> ring

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_rank_count_extension
