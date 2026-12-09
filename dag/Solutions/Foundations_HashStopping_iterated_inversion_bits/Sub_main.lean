import Definitions.Def_Foundations_HashStopping

open Foundations SigabaNeo

theorem solution (M A : Machine) (H : HashHistory.Word → HashHistory.Word) (w n sbits kbits : ℕ)
    (hlen : ∀ x : HashHistory.Word, x.length=w → (H x).length=w)
    (hlaw : ∀ x : HashHistory.Word, x.length=w → M.run x=PMF.pure (H x))
    (ow : ∀ q<n, ∀ B : Machine, WinBits kbits B.cost (B.solveProb (HashStopping.inversionLaw H w n q)))
    (budget : (2:ℝ)^sbits * (∑ q ∈ Finset.range n, HashStopping.factor M w q : ℕ) ≤ 2^kbits) :
    WinBits sbits A.cost (HashStopping.expMass w n H A).toReal := by
  exact HashStopping.secure M A H w n sbits kbits hlen hlaw ow budget
