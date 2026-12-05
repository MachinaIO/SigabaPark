import Definitions.Def_Foundations_ElGamalArithmeticSigma

open Foundations Foundations.ElGamalArithmeticSigma
variable {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
variable {d : ℕ} (ι : C ↪ ZMod q)

/-- Examples 20.4–20.6 specialize the honest-verifier zero-knowledge circuit protocol to encrypted products, bits and polynomials of arbitrary degree. -/
theorem Foundations.ElGamalArithmeticSigma.encrypted_arithmetic_proofs (g u : G) (hg : Function.Injective (fun a : ZMod q => a • g))
    (cs : Fin 3 → G × G) (c c' : G × G) (a : Fin (d+1) → ZMod q) :
    ProtocolFor ι g (productFormula g u cs) (∃ (r z : Fin 3 → ZMod q),
      (∀ i,enc g u (r i) (z i)=cs i) ∧ z 2=z 1*z 0) ∧
    ProtocolFor ι g (bitFormula g u c) (∃ (r : ZMod q) (b : Bool), enc g u r (b.toNat : ZMod q)=c) ∧
    ProtocolFor ι g (polynomialFormula g u c c' a) (∃ r v s w : ZMod q,
      enc g u r v=c ∧ enc g u s w=c' ∧ w=∑ i,a i*v^i.val) := by
  sorry
