import Definitions.Def_Foundations_Impl_DDHOT_Hybrid

open Cslib.Probability Foundations Foundations.DDHOT

theorem solution (P : DLog.ZpParams) [NeZero P.q] (δ : ZMod P.q) :
    (PMF.uniformOfFintype (ZMod P.q)).map (fun α => request P (pair P false δ α)) =
      (PMF.uniformOfFintype (ZMod P.q)).map (fun α => request P (pair P true δ α)) :=
  uniform_request_eq P δ
