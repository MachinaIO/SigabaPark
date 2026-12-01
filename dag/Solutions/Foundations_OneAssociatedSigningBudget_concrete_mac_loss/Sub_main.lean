import Definitions.Def_Foundations_OneAssociatedSigningBudget

open Foundations
open SigabaNeo Cslib OneAssociatedGame OneAssociatedSigningMachine
open OneAssociatedSigningInline (base span)
open Foundations.OneAssociatedSigningBudget

theorem solution (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (A : Machine 2) (admit : OneAssociatedCCA.Admitted p E I)
    (quota : ∀ V : Machine 1, WinBits p.mac.secBits V.cost (prob (EtM.OneTime.forge p.mac I V) (·=true))) :
    |outputsOne (real p E I true A)-outputsOne (real p E I false A)| ≤
    |outputsOne (OneAssociatedCCA.privacy p E I true A)-outputsOne (OneAssociatedCCA.privacy p E I false A)|+
      2*(∑ j ∈ Finset.range A.time,(upper p E A (I.machine MAC.Alg.sign).time j : ℝ)/2^p.mac.secBits) := by
  exact OneAssociatedSigningBudget.advantage p E I A admit quota
