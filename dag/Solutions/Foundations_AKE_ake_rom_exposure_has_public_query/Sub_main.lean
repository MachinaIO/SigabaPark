import Definitions.Def_Foundations_AKEROMPublicTrace

open Foundations
open SigabaNeo Cslib AKEPartner AKEConfirmation AKEROMTargetHost AKEROMTargetConfirm
open AKEROMPublicTrace

theorem solution (p : ROM.Params) (x v k : W) (A : Machine 2) (input : W) (s : History)
    (r : W × State History) (hr : r∈(A.runWith (AKEConfirmation.oracle (host p x v) (action p x) (some k))
      input {base:=s}).support) : consistent x r.2 := by
  exact AKEROMPublicTrace.occurs p x v k A input s r hr
