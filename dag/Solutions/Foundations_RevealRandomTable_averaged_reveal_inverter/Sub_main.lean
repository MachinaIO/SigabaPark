import Definitions.Def_Foundations_RevealRandomTable

open Foundations Foundations.RevealRandomTable SigabaNeo Foundations.RevealTapeDriver

variable {X : Type} [Fintype X] [Nonempty X] {n : ℕ}

theorem solution [NeZero n] (A : Machine 1) (N R : ℕ) (word : X → W) (f : W → W)
    (vlen : ∀ x,(word x).length≤R) (flen : ∀ x,(f (word x)).length≤N) :
    ∃ (j : Fin n) (t : Vec n X),realGame A f word n true ≤
      n*single (machine A N R f word t j) f word true := by
  exact Foundations.RevealRandomTable.reduction A N R word f vlen flen
