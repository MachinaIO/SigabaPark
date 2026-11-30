import Definitions.Def_Foundations_VerificationQueryBound

open Foundations
open SigabaNeo Cslib VerificationReplay VerificationSelector
open scoped ENNReal
open Foundations.VerificationQueryBound

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (A : Machine 2) :
    let a := A.machine.runOracle A.time (MAC.paramsWord p)
    (∀ j, (selectQuery p a [] j).IsQueryBounded j) ∧
    MAC.vqExp p I A true ≤ ∑ j ∈ Finset.range A.time,
      ((uniformWord p.keyLen).bind fun k => test p I k a [] j) true := by
  exact Foundations.VerificationQueryBound.native_bound p I A
