import Definitions.Def_Foundations_IBEIdentityCollisions

open Foundations Foundations.IBEIdentityCollisions


theorem solution : (11:ℚ)/256 < probability 10 256/2 := by
  apply IBEIdentityCollisions.ten <;> assumption
