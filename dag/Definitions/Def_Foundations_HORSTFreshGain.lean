import Definitions.Def_Foundations_HORSTHonestCoupling
/-! # Honest fresh-coordinate probability bounded by the raw HORST inverter
The honest experiment retains only forgeries at an unopened coordinate that
provide a preimage of that leaf. Averaging over the independent external
challenge gives the actual inverter's success probability. -/
namespace Foundations.HORSTFreshGain
open SigabaNeo Cslib Turing MerkleTree GeneralLamport.Native
open HORSTHonestCoupling HORSTPlantedDriver HORSTPlantedTranscript HORSTPlantedLayout
open HORSTRawInversion (flag good)
abbrev W := List Bool
theorem dominated (a : Config) (q : Params) (j : Position.Idx a) (f mask : W → W) (Ask Forge : Machine)
    (event : W → W → Bool) (y : W) :
    ((Probability.PMF.uniformOfFintype (Hybrid.Table a)).bind fun t =>
      trial a q j f mask Ask Forge (secrets a t) (images a j y t) y event) true ≤
      ((views a j q f mask Ask Forge y).map (event y)) true := by
  unfold views
  rw [PMF.map_bind,PMF.bind_apply,PMF.bind_apply]
  apply tsum_le_tsum
  intro t
  apply mul_le_mul_of_nonneg_left _ zero_le
  unfold trial
  rw [PMF.map_bind,PMF.bind_apply,PMF.bind_apply]
  apply tsum_le_tsum
  intro m
  apply mul_le_mul_of_nonneg_left _ zero_le
  split
  · simp
  · exact le_rfl

theorem average (a : Config) (q : Params) (j : Position.Idx a) (f mask : W → W) (Ask Forge : Machine)
    (event : W → W → Bool) (out : Hybrid.Bits a → PMF Bool)
    (estimate : ∀ x,let y:=a.f (PRF.funWord x);((views a j q f mask Ask Forge y).map (event y)) true≤out x true) :
    ((Probability.PMF.uniformOfFintype (Hybrid.Table a)).bind (honest a q j f mask Ask Forge event)) true≤
      ((Probability.PMF.uniformOfFintype (Hybrid.Bits a)).bind out) true := by
  rw [←coupling,PMF.bind_apply,PMF.bind_apply]
  apply tsum_le_tsum
  intro x
  exact mul_le_mul_of_nonneg_left ((dominated a q j f mask Ask Forge event (a.f (PRF.funWord x))).trans (estimate x)) zero_le

end Foundations.HORSTFreshGain
