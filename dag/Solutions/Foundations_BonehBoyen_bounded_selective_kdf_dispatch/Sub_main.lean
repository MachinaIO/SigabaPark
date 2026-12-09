import Definitions.Def_Foundations_BonehBoyenSelectiveDispatch

namespace Foundations.BonehBoyen.SelectiveDispatch
open SigabaNeo Cslib PuncturedPoints
open scoped ENNReal

theorem _root_.solution (P : CP) (hq : 3<P.val.q) (p : IBE.Params) (C : Selective.Components) (decode : Word → Option (F P))
    (κ : F P) (b : Bool) (A : Machine 3) (x y key : Word) (t : ℕ) :
    BLSOnlineLoss.Dominates ((BLSBoundedReduction.keep t)^(A.time+2))
      (SelectiveKDF.client P p C decode κ b A x y key) (client P p C decode κ b A x y key t) :=
  Foundations.BonehBoyen.SelectiveDispatch.setup P hq p C decode κ b A x y key t
end Foundations.BonehBoyen.SelectiveDispatch
