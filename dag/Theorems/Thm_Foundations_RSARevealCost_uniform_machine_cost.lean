import Definitions.Def_Foundations_RSARevealCost

open Foundations Foundations.RSARevealCost RSARevealDivisor

theorem Foundations.RSARevealCost.uniform_machine_cost : ∃ C D : ℕ, ∀ (rp : RSA.Params) (bs : Finset ℕ),
    (RSARevealDivisor.machine rp bs).M.cost ≤ C*(rp.primeBits+rp.e.size+1)^D := by
  sorry
