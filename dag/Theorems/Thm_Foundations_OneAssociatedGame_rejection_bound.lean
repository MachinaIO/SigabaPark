import Definitions.Def_Foundations_OneAssociatedGame

open SigabaNeo Foundations Foundations.OneAssociatedGame

theorem Foundations.OneAssociatedGame.rejection_bound (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (A : Machine 2) :
    |outputsOne (real p E M false A) - outputsOne (real p E M true A)| ≤
      |outputsOne (game p E M false true A) - outputsOne (game p E M true true A)| +
        prob (game p E M false true A) (fun y => y.2.2 = true) +
        prob (game p E M true true A) (fun y => y.2.2 = true) := by
  sorry
