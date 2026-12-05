import Definitions.Def_Foundations_FeistelNativeGame

open Foundations SigabaNeo Cslib Crypto.LubyRackoff Foundations.FeistelThreeGame Foundations.FeistelThreeTape

theorem solution (u s k n : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s k n) I) (A : Machine 1) :
    let F := round s k n I
    let D := observer u k n A
    |outputsOne (BlockCipher.bcExp (bcParams u k n) (BlockCipher.realPerm (bcParams u k n) (impl u s k n I)) A) -
      outputsOne (BlockCipher.bcExp (bcParams u k n) (BlockCipher.idealPerm (bcParams u k n)) A)| ≤
      ∑ j ∈ Finset.range 3, (Crypto.PRF.advantage F (feistel3Reduction F j D) : ℝ) +
      (2*(A.time.choose 2 : ℝ)*(2^n : ℝ)⁻¹ + (A.time.choose 2 : ℝ)*((2^n : ℝ)⁻¹)^2) := by
  dsimp only
  have obs (d : PMF (List Bool × Unit)) : outputsOne d = ((d.map FeistelNativeGame.bit) true).toReal := by
    unfold outputsOne prob
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    congr 2
    ext x
    simp [FeistelNativeGame.bit]
  rw [obs,obs,FeistelNativeGame.real _ _ _ _ _ hf,FeistelNativeGame.ideal]
  have h := FeistelThreeGame.bound u s k n I A
  simpa only [Crypto.PRP.advantage,Crypto.Game.coe_advantage,Crypto.Game.succProbability,ENNReal.coe_toNNReal_eq_toReal] using h
