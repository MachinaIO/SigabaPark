import Definitions.Def_Foundations_ThresholdBLSSource

open Foundations
open Foundations.ThresholdBLSSource
open SigabaNeo Turing Cslib Pairing ThresholdBLSLinear ThresholdBLSOracle ThresholdBLSSecurity
open SigabaNeo.Lattices.Algo
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable (mat : (n d : ℕ) → Fin n → ThresholdSpanSharing.Form (F P) (Fin d → F P))

open Classical

theorem solution (A : Adversary) (cap : Limits) (input : W) (Q : ℕ) :
    experiment P code mat A cap input Q=(start A cap input).bind fun
      | none => PMF.pure none
      | some c => if ThresholdSpanSharing.accepts (mat c.n c.d) c.coalition then PMF.pure none else
        game P code (mat c.n c.d) (fun ss => encodeTuple (List.ofFn ss)) c.coalition (client P A c) Q := by
  apply Foundations.ThresholdBLSSource.agreement <;> assumption
