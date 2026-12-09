import Definitions.Def_Foundations_BonehFranklinDispatchTicket

namespace Foundations.BonehFranklin.DispatchTicket
open SigabaNeo Cslib IndexedSimulator StoppedDispatch
open ROM (Word)
open scoped ENNReal

theorem _root_.solution (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) (t : ℕ) (fake : Bool) :
    BLSOnlineLoss.Dominates ((BLSBoundedReduction.keep t)^(A.time+1))
      ((TicketExperiment.game P p C b A fake).map (Prod.map id (pack P))) (game P p C b A t fake) :=
  Foundations.BonehFranklin.DispatchTicket.mass P p C b A t fake
end Foundations.BonehFranklin.DispatchTicket
