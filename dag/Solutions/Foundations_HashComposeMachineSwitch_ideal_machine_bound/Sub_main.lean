import Definitions.Def_Foundations_HashComposeMachineSwitch

open Foundations
open SigabaNeo Cslib HashComposeMachineView EncodedPRF HashComposeTrace
open Foundations.HashComposeMachineSwitch

theorem solution {K M X Y : Type} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (μ : PMF K) (h : K → M → X) (c : Codec M Y)
    (A : Machine 1) (x : W) (ε : ℝ) (hn : 0 ≤ ε)
    (pair : ∀ a b, a≠b → prob μ (fun k => h k a = h k b) ≤ ε) :
    let U := Probability.PMF.uniformOfFintype (X → Y)
    let V := Probability.PMF.uniformOfFintype (M → Y)
    |win c A x (composeLaw μ h U) - win c A x V| ≤ (A.time.choose 2 : ℝ)*ε := by
  exact Foundations.HashComposeMachineSwitch.switch_bound μ h c A x ε hn pair
