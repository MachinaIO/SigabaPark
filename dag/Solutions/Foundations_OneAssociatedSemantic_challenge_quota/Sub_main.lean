import Definitions.Def_Foundations_OneAssociatedSemantic

open Foundations
open Cslib SigabaNeo OneAssociatedGame AuthenticatedRejection
open Foundations.OneAssociatedSemantic

theorem solution {α : Type} (p : Params) (M : Impl MAC.sig) (km : W) (pg : P 2 α) (cs : History) :
    ProbOracleComp.IsQueryBounded (route p M km pg cs) (if cs=[] then 1 else 0) := by
  exact OneAssociatedSemantic.quota p M km pg cs
