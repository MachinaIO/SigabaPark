import Definitions.Def_Foundations_ThresholdBLSGroupedSource

open Foundations
open Foundations.ThresholdBLSGroupedSource
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSelection
open ThresholdBLSOracle ThresholdBLSSecurity SigabaNeo.Lattices.Algo
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable (counts : (n d : ℕ) → Fin n → ℕ)
variable (mat : (n d : ℕ) → Row (counts n d) → ThresholdSpanSharing.Form (F P) (Fin d → F P))

open Classical

theorem solution (A : Adversary) (cap : Limits) (maxRows : ℕ) (input : W) (Q : ℕ) :
    experiment P code counts mat A cap maxRows input Q=(start A cap input).bind fun
    | none => PMF.pure none
    | some c => if maxRows < ∑ i,counts c.n c.d i ∨ ThresholdSpanSharing.accepts (mat c.n c.d) (rows counts c) then PMF.pure none else
      game P code (mat c.n c.d) (grouped (counts c.n c.d)) (rows counts c) (client P counts A c) Q := by
  apply Foundations.ThresholdBLSGroupedSource.agreement <;> assumption
