import Definitions.Def_Foundations_BLSAggregateResources
namespace Foundations.BLSAggregateTotal
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateHost MerkleBounds
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
theorem programEq (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)) :
    let j := arg P code K R T pop Q t L M A
    BLSClosedAggregate.machine P code K R T pop Q t L M A = BLSClosedDriver.machine (BLSAggregateEnvelopeCost.driver j).stages j.A := rfl
theorem composeCosts (K d C e : ℕ) : ∃ k f : ℕ, ∀ x y t : ℕ, y≤C*(x+1)^e → t≤K*(y+1)^d → t≤k*(x+1)^f := by
  have X : Poly id (id : ℕ → ℕ) := linear (by intro x;simp)
  have inner := (const C).mul ((X.add (const 1)).pow e)
  obtain ⟨k,f,H⟩ := (const K).mul ((inner.add (const 1)).pow d)
  exact ⟨k,f,fun x y t hy ht => ht.trans ((Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right hy 1) d)).trans (H x))⟩
end Foundations.BLSAggregateTotal
