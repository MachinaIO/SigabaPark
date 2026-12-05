import Definitions.Def_Foundations_GeneralLamportNativeInversion

open SigabaNeo Foundations Foundations.GeneralLamport.Native

theorem Foundations.GeneralLamport.Native.reduction_laws :
    ∀ (a : Config) (A : Machine 1),
      Hybrid.world a A (PRF.realFun a.p a.I)=(Signature.forgeExp a.q a.impl (some 1) A).map (outcomeBit a.q) ∧
      Hybrid.world a A (PRF.idealFun a.p)=Hybrid.ideal a A ∧
      Hybrid.ideal a A true ≤ ∑ j : Position.Idx a, Inversion.game a A j true := by
  sorry
