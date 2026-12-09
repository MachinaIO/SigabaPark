import Definitions.Def_Foundations_CBCBranchPaths

open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CBCFixedView (trees codec)
open Foundations.CBCBranchPaths

theorem solution {m n L : ℕ} (e : Block m ↪ CBCInput n L)
    (A : Machine 1) (x : W) (pf : Paths e A x) :
    let D := trees (m) n A x
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Block (m) → Block n)
    |prob (experiment D (U.map (fun g => cbcMacFinite g ∘ e))) (·=true) -
      prob (experiment D V) (·=true)| ≤ (A.time:ℝ)^2*(L:ℝ)^2/(2*2^n) := by
  exact Foundations.CBCBranchPaths.smooth e A x pf
