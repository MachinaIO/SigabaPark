import Definitions.Def_Foundations_RSARevealTableLaw

open Foundations Foundations.RSARevealTableLaw Cslib.Probability.PMF RSARevealRange RSARevealResidues
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]

theorem solution (e b T : ℕ) (hb : b<n) (y : (ZMod n)ˣ) (m : I → Bool)
    [Nonempty (Accepted e b hb y m)] (pay : Accepted e b hb y m → ℝ) :
    let μ := sampled e b T hb y m
    (∑ z : Accepted e b hb y m, (μ (some z)).toReal * pay z) =
      (1-(μ none).toReal)*((∑ z, pay z)/Fintype.card (Accepted e b hb y m)) := by
  exact Foundations.RSARevealTableLaw.normalized e b T hb y m pay
