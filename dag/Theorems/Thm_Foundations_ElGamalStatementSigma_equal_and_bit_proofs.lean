import Definitions.Def_Foundations_ElGamalStatementSigma

open Foundations Foundations.ElGamalStatementSigma
variable {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
variable (g : G) (ι : C ↪ ZMod q) [AddCommGroup C] [Fintype C] [DecidableEq C]

/-- Examples 20.1–20.3 prove two-key plaintext equality, reencryption and bit plaintext membership using explicit linear and OR Sigma protocols. -/
theorem Foundations.ElGamalStatementSigma.equal_and_bit_proofs (hg : Function.Surjective (fun a : ZMod q => a • g)) :
    (equalP g ι).Sound ∧ (equalP g ι).HVZK ∧
    (∀ r y,(equalP g ι).rel r y ↔ ∃ a,opens g r.1 a y.1 ∧ opens g r.2 a y.2) ∧
    (cp g ι).Sound ∧ (cp g ι).HVZK ∧ (∀ u a b,(∃ r,(cp g ι).rel r (rerand u a b)) ↔
      ∃ (s t : ZMod q) (m : G),opens g s m (u,a) ∧ opens g t m (u,b)) ∧
    (bitP g ι).Sound ∧ (bitP g ι).HVZK ∧ (∀ y,(∃ w,(bitP g ι).rel w (choices g y)) ↔
      ∃ (r : ZMod q) (b : Bool),opens g r (if b then g else 0) y) := by
  sorry
