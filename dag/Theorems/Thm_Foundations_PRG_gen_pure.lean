import Definitions.Def_Foundations_PRG

open SigabaNeo Foundations

theorem Foundations.PRG.gen_pure (p : PRG.Params) (g : Impl PRG.sig) (s : List Bool) :
    ∃ r : List Bool, PRG.gen p g s = PMF.pure r := by
  sorry
