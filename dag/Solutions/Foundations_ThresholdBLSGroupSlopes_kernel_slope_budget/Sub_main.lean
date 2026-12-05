import Definitions.Def_Foundations_ThresholdBLSGroupSlopes

open Foundations Foundations.ThresholdBLSGroupSlopes
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear
open ShamirRoot RSAHashStages RSAHashWires ThresholdBLSRowTape ThresholdBLSSelection
open ThresholdSpanTape ThresholdBLSGroupReply PrimeShamirTapeSchemes
variable (P : Certified.Params) {n d : ℕ} (counts : Fin n → ℕ)
variable (M : Row counts → Linear P.val.q d)
open MerkleBounds GQCost ThresholdBLSBudgetRules

theorem solution {ι : Type} {z : ι → ℕ} (p : ι → Certified.Params) (N D : ι → ℕ)
    (c : ∀ i, Fin (N i) → ℕ) (m : ∀ i, Row (c i) → Linear (p i).val.q (D i))
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (p i))) (hn : Poly z N) (hd : Poly z D)
    (hr : Poly z (fun i => (List.ofFn (c i)).sum)) : Poly z (fun i => (machine (p i) (c i) (m i)).cost) := by
  exact Foundations.ThresholdBLSGroupSlopes.budget p N D c m hp hn hd hr
