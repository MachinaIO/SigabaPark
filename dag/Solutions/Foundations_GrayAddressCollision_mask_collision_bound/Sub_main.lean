import Definitions.Def_Foundations_GrayAddressCollision

open Foundations SigabaNeo Cslib Foundations.PrefixCBCExpansion Foundations.GrayParallelMAC Foundations.GrayAddressCollision

theorem solution {n : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (S : Finset (Fin (2^n) × Block n)) :
    prob (Probability.PMF.uniformOfFintype (Block n)) (fun s => ¬ Set.InjOn (address e s) (S : Set _)) ≤
      (S.card.choose 2 : ℝ)/2^n := by
  exact batch e S
