import Definitions.Def_Foundations_BonehFranklinDispatchTicket

namespace Foundations.BonehFranklin.DispatchTicket
open SigabaNeo Cslib IndexedSimulator StoppedDispatch
open ROM (Word)
open scoped ENNReal

theorem _root_.Foundations.BonehFranklin.bounded_stopped_ticket_acceptance (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) (t : ℕ) (fake : Bool) :
    ((BLSBoundedReduction.keep t)^(A.time+1)).toReal*NativeGap.dh P p C A b fake ≤ prob (game P p C b A t fake) hits := by sorry
end Foundations.BonehFranklin.DispatchTicket
