import Definitions.Def_Foundations_PKEHeaderMachines

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.HeaderMachines Turing
open Foundations.PKE.AuthenticatedHeader (pack)
open scoped ENNReal

theorem solution (N D : ℕ) (I : Impl sig) (hd : D≤N) :
    (encrypt N I).cost+(decrypt N D I).cost ≤ jointBudget N (cost I) := by
  exact Foundations.PKE.HeaderMachines.joint_cost N D I hd
