import Definitions.Def_Foundations_RainbowTableEndpointCosts
import Definitions.Def_Foundations_PasswordChallenge

/-! # Cost of checking supplied candidate rows with the native password verifier

When each endpoint-matching row contributes one proposed certificate, this
counts the time of all native verifier invocations and one description of
the shared verifier. Independently, every stored start and end word counts
toward table space. The bound permits duplicate endpoints and repeated queries.
It accounts for verification of the supplied certificates only.
-/
namespace Foundations.RainbowTableVerificationBudget
open SigabaNeo RainbowTable RainbowTableEndpointCosts PasswordChallenge

theorem budget (p : ID.Params) (n m : ℕ) (hash : Machine) (rows : List (RainbowTable.Word × RainbowTable.Word)) (qs : List RainbowTable.Word)
    (width : ∀ r ∈ rows, r.1.length=n ∧ r.2.length=n) :
    let V := verifier p n m hash
    (serialize rows).length + V.descLen + total rows qs * V.time ≤
      rows.length*(2*n) + (qs.length*rows.length+1)*(wrapperBound p n m*hash.cost) := by
  intro V
  have storage : (serialize rows).length=rows.length*(2*n) := by
    induction rows with
    | nil => simp [serialize]
    | cons r rs ih =>
      have hw := width r (by simp)
      have tail := ih (fun z hz => width z (by simp [hz]))
      change (r.1++r.2++serialize rs).length=_
      simp [tail,hw.1,hw.2,Nat.succ_mul];omega
  have whole := verifier_cost p n m hash
  have ht : V.time≤wrapperBound p n m*hash.cost := (show V.time≤V.cost by unfold Machine.cost;omega).trans whole
  have hd : V.descLen≤wrapperBound p n m*hash.cost := (show V.descLen≤V.cost by unfold Machine.cost;omega).trans whole
  have checks := Nat.mul_le_mul (aggregate rows qs) ht
  rw [storage,Nat.add_mul,one_mul]
  omega

end Foundations.RainbowTableVerificationBudget
