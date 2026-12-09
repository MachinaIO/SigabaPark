import Definitions.Def_Foundations_OneAssociatedPrivacyBudget

open Foundations
open SigabaNeo Cslib Turing CSM EtMR HashSignS NonceRouteWorkspace OneAssociatedGame
open OneAssociatedPrivacyExchange (scale span)
open OneAssociatedPrivacyInline (carrierM handlers)
open Foundations.OneAssociatedPrivacyBudget

theorem Foundations.OneAssociatedPrivacyBudget.complete_cost (p : Params) (I : Impl MAC.sig) (k : W) (A : Machine 2) (R : ℕ) :
    (OneAssociatedPrivacyInline.machine p I k A R).cost≤RedJointCost.factorFor 2 1*
      (work p A.time R (scale p A.time R I k) I)^20*A.cost := by
  sorry
