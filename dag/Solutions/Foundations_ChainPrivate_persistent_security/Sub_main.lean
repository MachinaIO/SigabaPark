import Definitions.Def_Foundations_ChainPrivate

open Foundations SigabaNeo

theorem solution (w n s b : ℕ) (M : Machine) (H : List Bool → List Bool)
    (len : ∀ x : List Bool,x.length=w → (H x).length=w)
    (hash : ∀ x : List Bool,x.length=w → M.run x=PMF.pure (H x))
    (hard : ∀ j,1≤j → j≤n → ∀ B : Machine,WinBits s B.cost (B.solveProb (ChainIndex.inversion H w j)))
    (loss : (2:ℝ)^b*(∑ q ∈ Finset.range n, ChainReplay.factor w q*M.cost^6 : ℕ) ≤ 2^s) :
    ∀ A : Machine 1, WinBits b A.cost (ChainPrivate.game A H w n true).toReal := by
  exact fun A => ChainPrivate.secure M A H w n s b len hash hard loss
