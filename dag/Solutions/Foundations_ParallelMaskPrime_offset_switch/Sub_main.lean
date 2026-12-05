import Definitions.Def_Foundations_ParallelMaskPrime

open Foundations
open Cslib SigabaNeo EncodedPRF HashComposeTrace
open Foundations.ParallelMaskPrime

theorem solution {p L : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [Nonempty Y]
    (index : Fin L ↪ ZMod p) (a : Tree (Fin L × ZMod p) Y)
    (Q : ℕ) (depth : ∀ f, (record f a).2.length ≤ Q*L) :
    let K := Probability.PMF.uniformOfFintype (ZMod p)
    let U := Probability.PMF.uniformOfFintype (ZMod p → Y)
    let V := Probability.PMF.uniformOfFintype ((Fin L × ZMod p) → Y)
    |prob (K.bind fun k => U.map fun f => (transcript (f ∘ offset index k) a).1) (·=true) -
      prob (V.map fun f => (transcript f a).1) (·=true)| ≤ ((Q*L).choose 2 : ℝ)/p := by
  exact Foundations.ParallelMaskPrime.switch_bound index a Q depth
