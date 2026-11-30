import Definitions.Def_Foundations_MerkleLeafCoins

open Foundations Foundations.MerkleLeafCoins SigabaNeo Cslib Cslib.Probability.PMF

theorem solution (q d : ℕ) [NeZero q] (M : Machine) (x : List Bool)
    (read : List Bool → Fin d → Fin q) (eq : (M.run x).map read=uniformOfFintype (Fin d → Fin q)) :
    q^d ∣ 2^M.time := by
  exact Foundations.MerkleLeafCoins.necessary q d M x read eq
