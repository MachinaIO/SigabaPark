import Definitions.Def_Foundations_ParallelSampledPorts

open SigabaNeo Cslib Foundations Foundations.ParallelPortTape Foundations.PrefixCBCExpansion Foundations.ParallelSampledPorts

theorem Foundations.ParallelSampledPorts.cached_caller (w p t n L : ℕ) (A : Machine 1) (x input : W) (v : W → W)
    (hv : ∀ y,(v y).length≤n) :
    let B := machine w p t n L A x
    ((ParallelOuterCache.machine n B).runWith (FeistelCacheTables.host v) input ()).map Prod.fst =
      (Probability.PMF.uniformOfFintype (Block n → Block n)).bind fun g =>
        (uniformWord t).bind fun k => (A.runWith (ParallelRuntimeVector.host
          (answer w p n L (ParallelOuterCache.ports n g v) k)) x ()).map Prod.fst := by
  sorry
