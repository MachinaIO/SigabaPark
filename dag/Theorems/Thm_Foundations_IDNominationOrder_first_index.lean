import Definitions.Def_Foundations_IDNominationOrder

open SigabaNeo Cslib Foundations Foundations.IDNominationOrder Foundations.IDHostCircuit

/-- The winning row is selected in verifier-slot order. Identical challenge pairs in several log positions nominate their earliest occurrence. -/
theorem Foundations.IDNominationOrder.first_index (key : W) (j : ℕ) (rows : List W) :
    first true key (unary j) rows =
      if key∈rows then encodeTuple [unary (j+rows.idxOf key)] else [] := by
  sorry
