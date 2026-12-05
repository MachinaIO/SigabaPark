import Definitions.Def_Foundations_GeneralLamportNativeBound

open SigabaNeo Foundations Foundations.GeneralLamport.Native

theorem Foundations.GeneralLamport.Native.oneTime_advantage :
    ∀ (a : Config) (A : Machine 1),
      prob (Signature.forgeExp a.q a.impl (some 1) A) (Signature.Wins a.q) ≤
        a.ids.length*averageOW a A+prfAdvantage a A := by
  sorry
