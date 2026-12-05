import Definitions.Def_Foundations_BonehBoyenHeaderHybrid

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.HeaderHybrid
open SigabaNeo Cslib
open scoped ENNReal
variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

theorem Foundations.BonehBoyen.selective_header_error : Probability.PMF.CoupledWithin ((coins F).map (left F)) (independent F)
    (Fintype.card F : ℝ≥0∞)⁻¹ := by sorry
