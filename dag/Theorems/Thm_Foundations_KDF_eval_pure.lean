import Definitions.Def_Foundations_KDF

open SigabaNeo Foundations

theorem Foundations.KDF.eval_pure (p : KDF.Params) (h : Impl KDF.sig) (x y : List Bool) :
    ∃ z : List Bool, KDF.eval p h x y = PMF.pure z := by
  sorry
