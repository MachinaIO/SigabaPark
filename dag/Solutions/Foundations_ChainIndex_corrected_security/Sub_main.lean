import Definitions.Def_Foundations_ChainIndex

open Foundations SigabaNeo

theorem solution (M A : Machine) (H : HashHistory.Word → HashHistory.Word) (w n bits kbits : ℕ)
    (len : ∀ x : HashHistory.Word, x.length=w → (H x).length=w)
    (law : ∀ x : HashHistory.Word, x.length=w → M.run x=PMF.pure (H x))
    (hard : ∀ j, 1≤j → j≤n → ∀ B : Machine, WinBits kbits B.cost (B.solveProb (ChainIndex.inversion H w j)))
    (budget : (2:ℝ)^bits*(∑ q ∈ Finset.range n, HashStopping.factor M w q : ℕ) ≤ 2^kbits) :
    WinBits bits A.cost (ChainIndex.experiment A H w n).toReal := by
  exact ChainIndex.secure M A H w n bits kbits len law hard budget
