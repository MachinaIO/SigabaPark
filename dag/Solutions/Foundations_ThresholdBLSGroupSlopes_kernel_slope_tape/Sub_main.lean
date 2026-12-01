import Definitions.Def_Foundations_ThresholdBLSGroupSlopes

open Foundations Foundations.ThresholdBLSGroupSlopes
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear
open ShamirRoot RSAHashStages RSAHashWires ThresholdBLSRowTape ThresholdBLSSelection
open ThresholdSpanTape ThresholdBLSGroupReply PrimeShamirTapeSchemes
variable (P : Certified.Params) {n d : ℕ} (counts : Fin n → ℕ)
variable (M : Row counts → Linear P.val.q d)

theorem solution (J : Finset (Fin n)) (denied : ¬ThresholdSpanSharing.accepts M (ThresholdBLSSpan.rows Sigma.fst J)) :
    ∃ u,(machine P counts M).run (List.ofFn fun i => decide (i∈J))=
      PMF.pure (pack (k P) (fun i => M (row counts i) (1,u))) ∧ ∀ i : Row counts,i.1∈J → M i (1,u)=0 := by
  exact Foundations.ThresholdBLSGroupSlopes.run P counts M J denied
