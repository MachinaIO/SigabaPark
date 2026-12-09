import Definitions.Def_Foundations_BonehFranklinStoppedDispatch

namespace Foundations.BonehFranklin.StoppedDispatch
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open scoped ENNReal

theorem _root_.solution (P : CP) (p : IBE.Params) (C : Components) (a β ρ z : Fin P.val.q)
    (idx t : ℕ) (b : Bool) (A : Machine 3) :
    let d := ticket P a β ρ z
    BLSOnlineLoss.Dominates ((BLSBoundedReduction.keep t)^A.time)
      ((experiment P p C d idx b A).map (Prod.map id (pack P)))
      (A.runWith (ports P p C d idx t b) (encodeTuple [IBE.paramsWord p,d.masterTwist]) (pack P {})) :=
  Foundations.BonehFranklin.StoppedDispatch.adaptive P p C a β ρ z idx t b A
end Foundations.BonehFranklin.StoppedDispatch
