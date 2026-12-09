import Definitions.Def_Foundations_ProximityMultiplier

open Foundations SigabaNeo Cslib Foundations.ProximityMultiplier SigabaNeo.Lattices.Algo Cslib.Probability.PMF

theorem Foundations.ProximityMultiplier.sample_cost_and_bias (P w T t : ℕ) [Fact P.Prime] (hw : 2*P ≤ 2^w) :
    (SubsetSumCoinTape.machine w P T).cost ≤ SubsetSumCoinTape.budget w T ∧
    (SubsetSumCoinTape.machine w P T).run [] = (draw P T).map (fun z => toBits w z.val) ∧
    (∀ (test : (Fin t → ZMod P) → Bool),
      dist ((pi fun _ : Fin t => draw P T).map test)
        ((uniformOfFintype (Fin t → ZMod P)).map test) ≤ t*((2^T % P : ℕ):ℝ)/(2:ℝ)^T) := by
  sorry
