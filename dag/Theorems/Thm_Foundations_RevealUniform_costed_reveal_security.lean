import Definitions.Def_Foundations_RevealUniform

open Foundations Foundations.RevealUniform SigabaNeo Foundations.RevealTapeDriver Foundations.RevealRandomTable

theorem Foundations.RevealUniform.costed_reveal_security : ∃ C d : ℕ,∀ (X : Type) [Fintype X] [Nonempty X] (n : ℕ) [NeZero n]
    (A : Machine 1) (N R : ℕ) (word : X → W) (f : W → W) (hw : ∀ x,(word x).length≤R)
    (hf : ∀ x,(f (word x)).length≤N),∃ B : Machine,
    B.cost≤C*(A.time+R+N+n+1)^d*A.cost ∧ realGame A f word n true≤n*single B f word true := by
  sorry
