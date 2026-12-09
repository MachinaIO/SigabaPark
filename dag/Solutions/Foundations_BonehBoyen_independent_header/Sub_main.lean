import Definitions.Def_Foundations_BonehBoyenHeaderHybrid

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.HeaderHybrid
open SigabaNeo Cslib
open scoped ENNReal
variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

theorem solution : (independent F).map (fun s => (s.1,s.2.2)) =
    Probability.PMF.uniformOfFintype (F × F) := by
  apply Foundations.BonehBoyen.HeaderHybrid.header <;> assumption
