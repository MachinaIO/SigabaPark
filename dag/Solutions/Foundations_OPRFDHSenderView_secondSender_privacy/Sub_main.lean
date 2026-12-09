import Definitions.Def_Foundations_OPRFDHFinalHash

open Foundations Foundations.OPRFDHSenderView
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal
variable {F V Y : Type} [Field F] [DecidableEq F] [Fintype F] [Fintype Fˣ]
  [Fintype Y] [Nonempty Y]

theorem solution (a k : F) (respond : F → PMF (V × F)) (cache : V → F → Option Y)
    (Q : ℕ) (queries : ∀ v, (Finset.univ.filter (fun x => (cache v x).isSome)).card ≤ Q) :
    CloseTo ((run a k respond).bind (finishHash cache)) (simulatedHash a k respond cache)
      ((Q:ℝ≥0∞)*(Fintype.card Fˣ : ℝ≥0∞)⁻¹) := by
  exact Foundations.OPRFDHSenderView.final_privacy a k respond cache Q queries
