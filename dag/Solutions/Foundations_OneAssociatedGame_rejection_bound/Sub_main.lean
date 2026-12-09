import Definitions.Def_Foundations_OneAssociatedGame

open SigabaNeo Foundations Foundations.OneAssociatedGame

theorem solution (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (A : Machine 2) :
    |outputsOne (real p E M false A) - outputsOne (real p E M true A)| ≤
      |outputsOne (game p E M false true A) - outputsOne (game p E M true true A)| +
        prob (game p E M false true A) (fun y => y.2.2 = true) +
        prob (game p E M true true A) (fun y => y.2.2 = true) := by
  have h₀ := hop p E M false A
  have h₁ := hop p E M true A
  have a := abs_sub_le (outputsOne (real p E M false A)) (outputsOne (game p E M false true A))
    (outputsOne (real p E M true A))
  have b := abs_sub_le (outputsOne (game p E M false true A)) (outputsOne (game p E M true true A))
    (outputsOne (real p E M true A))
  rw [abs_sub_comm (outputsOne (game p E M true true A))] at b
  linarith
