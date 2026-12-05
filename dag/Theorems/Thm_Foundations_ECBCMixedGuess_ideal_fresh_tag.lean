import Definitions.Def_Foundations_ECBCMixedGuess

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto Turing PrefixCBCExpansion HashComposeMachineView PRFMAC
open ECBCMixedPackage (raw)
open scoped ENNReal
open Foundations.ECBCMixedGuess

theorem Foundations.ECBCMixedGuess.ideal_fresh_tag (T w : ℕ) (p : MAC.Params) (valid : ∀ x, MAC.IsMsg p x ↔ x.length≤T) (A : Machine 1) :
    let U := Probability.PMF.uniformOfFintype (Relay.WordLe T → Block w)
    (U.bind fun f => gameWith p (fun x => PMF.pure (raw f x)) A) true ≤ ((2:ℝ≥0∞)^w)⁻¹ := by
  sorry
