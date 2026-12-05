import Definitions.Def_Foundations_ElGamalRangeSigma

open Foundations Foundations.ElGamalRangeSigma
open Cslib CommittedCircuitVector SigmaCircuit
variable {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
variable {d : ℕ} [Fintype G] (ι : C ↪ ZMod q)

/-- The integer range language, protocol correctness, special soundness, simulation acceptance and d-fold ordinary-DDH simulation loss hold for the same proof. -/
theorem Foundations.ElGamalRangeSigma.integer_range_proof (g u v e : G) (hg : Function.Bijective (fun a : ZMod q => a • g)) :
    let F := rangeGates (q:=q) (d:=d) g u v e
    let P := protocol (n:=d+2) (m:=d) (V:=G × G × ZMod q) ι g
    ((∃ x,P.rel x F) ↔ Lang (q:=q) g u v e d) ∧
    (∀ r z : ZMod q, v=r • g → e=r • u+z • g → ((∃ x,P.rel x F) ↔ z.val<2^d)) ∧ P.Correct ∧ P.Sound ∧
    (∀ y c, ∀ t∈(P.sim y c).support,P.accept y t.1 c t.2) ∧
    ∀ x, P.rel x F → ∀ c (D : CommittedCircuit.Transcript q (d+2) d G (G × G × ZMod q) → PMF Bool) (δ : ℝ),
      let T := fun a => SigmaAuxiliary.auxTest (inner ι g) F c D (shift (fun i => x (F.left i) • g) a)
      (∀ i<d, |(CommittedCircuit.ddh (q:=q) g false (CommittedCircuit.test (q:=q) g T i) true).toReal -
        (CommittedCircuit.ddh (q:=q) g true (CommittedCircuit.test (q:=q) g T i) true).toReal| ≤ δ) →
      |((P.view x F c).bind D true).toReal-((P.sim F c).bind D true).toReal| ≤ d*δ := by
  sorry
