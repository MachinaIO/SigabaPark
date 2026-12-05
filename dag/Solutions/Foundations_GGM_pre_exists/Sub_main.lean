import Definitions.Def_Foundations_Impl_GGM_Pre

open SigabaNeo Foundations

theorem solution (p : PRG.Params) (t1 : ℕ) :
    ∃ c d : ℕ, GGM.PreSpec p t1 c d :=
  ⟨_, _, GGMPre.preSpec p t1⟩
