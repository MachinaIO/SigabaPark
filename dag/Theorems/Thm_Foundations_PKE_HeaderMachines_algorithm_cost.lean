import Definitions.Def_Foundations_PKEHeaderMachines

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.HeaderMachines Turing
open Foundations.PKE.AuthenticatedHeader (pack)
open scoped ENNReal

theorem Foundations.PKE.HeaderMachines.algorithm_cost (N D : ℕ) (I : Impl sig) (hd : D≤N) :
    (encrypt N I).cost+(decrypt N D I).cost ≤ jointBudget N (cost I) := by
  sorry
