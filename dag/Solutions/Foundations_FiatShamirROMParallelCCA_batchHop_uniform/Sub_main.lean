import Definitions.Def_Foundations_FiatShamirROMParallelCCA

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation)
    (b : Bool) (A : Machine 3) (simulated : ROM.Word → FiatShamirROMParallelCCA.Batch) (ε : ℝ≥0∞)
    (hop : ∀ k ∈ (ROMPKE.keyGen h p I ROM.empty).support, ∀ xs s,
      Probability.CloseTo (FiatShamirROMParallelCCA.decrypt h p I k.1.2 xs s) (simulated k.1.1 xs s) ε) :
    Probability.CloseTo (FiatShamirROMParallelCCA.game h p I b A (fun _ => FiatShamirROMParallelCCA.decrypt h p I))
      (FiatShamirROMParallelCCA.game h p I b A (fun pk _ => simulated pk)) ε := by
  exact FiatShamirROMParallelCCA.game_hop h p I b A simulated ε hop
