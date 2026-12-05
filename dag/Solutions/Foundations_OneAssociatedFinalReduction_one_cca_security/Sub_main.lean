import Definitions.Def_Foundations_OneAssociatedFinalReduction

open Foundations
open SigabaNeo Cslib OneAssociatedGame
open OneAssociatedPrivacyTrial (observer)
open Foundations.OneAssociatedFinalReduction

theorem solution (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (A : Machine 2) (admit : OneAssociatedCCA.Admitted p E I)
    (secure : Cipher.SemanticallySecure p.cipher E)
    (quota : ∀ V : Machine 1,WinBits p.mac.secBits V.cost (prob (EtM.OneTime.forge p.mac I V) (·=true))) :
    |outputsOne (real p E I true A)-outputsOne (real p E I false A)|≤
      Real.sqrt ((upper p E I A:ℝ)/2^p.cipher.secBits)+
        2*(∑ j ∈ Finset.range A.time,(OneAssociatedSigningBudget.upper p E A (I.machine MAC.Alg.sign).time j:ℝ)/2^p.mac.secBits) := by
  exact OneAssociatedFinalReduction.advantage p E I A admit secure quota
