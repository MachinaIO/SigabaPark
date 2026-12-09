import Definitions.Def_Foundations_Impl_PRFMAC

open SigabaNeo Foundations

theorem Foundations.PRFMAC.eval_pure (p : PRF.Params) (f : Impl PRF.sig) (k x : List Bool) :
    ∃ y : List Bool, PRF.eval p f k x = PMF.pure y := by
  sorry
