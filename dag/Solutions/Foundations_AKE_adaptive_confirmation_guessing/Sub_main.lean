import Definitions.Def_Foundations_AKEConfirmation

open Foundations
open SigabaNeo Cslib AKEPartner
variable {ports : ℕ} {S : Type}
open AKEConfirmation

theorem solution (O : Q ports → StateT S PMF W) (action : Q ports → S → Action)
    (A : Machine ports) (input : W) (s : S) (n : ℕ) :
    ((uniformWord n).bind (fun k => score O action A input k s)) true≤(A.time : ENNReal)*((1:ENNReal)/2^n) := by
  exact AKEConfirmation.blind_bound O action A input s n
