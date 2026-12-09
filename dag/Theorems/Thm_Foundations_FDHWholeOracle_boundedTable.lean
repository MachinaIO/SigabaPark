import Definitions.Def_Foundations_FDHWholeOracle

open Foundations FDHWholeOracle
open SigabaNeo Cslib ROM

/-- The complete finite table has the same output distribution as mixed public and private lazy ROM calls over arbitrary bounded bit strings. -/
theorem Foundations.FDHWholeOracle.boundedTable {α : Type} (h : ROM.Params) (C : Client α) :
    (ProbOracleComp.runWith (host h) C empty).map Prod.fst=eager h C := by sorry
