import Definitions.Def_Foundations_KDF

open SigabaNeo Foundations

theorem Foundations.IterOneWay.eval_pure (q : IterOneWay.Params) (g : Impl IterOneWay.sig)
    (x : List Bool) : ∃ y : List Bool, IterOneWay.eval q g x = PMF.pure y := by
  sorry
