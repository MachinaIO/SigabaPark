import Definitions.Def_Foundations_IDPrivateGameCost
/-! # Unrestricted repeated impersonation reduces to one ordinary verifier
Boneh–Shoup, Lemma 19.6. For every positive number of concurrent verifiers,
one native four-channel adversary achieves the repeated success probability
divided by that number. Its uniform cost includes every private register. -/
namespace Foundations.IDPrivateGuess
open SigabaNeo Cslib IDRepeatedHost
open scoped ENNReal
theorem unrestricted : ∃ K d : ℕ,∀ (p : ID.Params) (I : Impl ID.sig) (r : ℕ) [NeZero r] (A : Machine 4),
    ∃ j : Fin r,let B := IDPrivateGame.machine j p I A
      B.cost≤K*(IDPrivateGameCost.size ⟨p,I,A,r,j⟩+1)^d ∧
      ((real r p I A).map (fun a => (winner a.2.2).isSome) true)/r ≤
        (ID.exp p I ID.Attack.eavesdropping B).map (fun a => a.2.won) true := by
  obtain ⟨K,d,fee⟩ := IDPrivateGameCost.uniform
  refine ⟨K,d,?_⟩
  intro p I r _ A
  obtain ⟨j,loss⟩ := IDPrivateGame.loss p I r A
  exact ⟨j,fee ⟨p,I,A,r,j⟩,loss⟩
end Foundations.IDPrivateGuess
