import Definitions.Def_Foundations_MerkleLeafCoins

open Foundations Foundations.MerkleLeafCoins SigabaNeo Cslib MerkleIndexedForger MerkleTreeOracle IndexedSignatureTree

theorem Foundations.MerkleLeafCoins.adaptive_leaf_machine {W K C α σ : Type} (w d : ℕ)
    (U : ProbOracleComp (fun _ : W => List (Fin (2^w)) × PathSig K C) α)
    (O : (q : W × List (Fin (2^w))) → StateT σ PMF (PathSig K C)) (st : σ) :
    ProbOracleComp.runWith O (ProbOracleComp.simulate (request w d) U) st =
      ProbOracleComp.runWith O (ProbOracleComp.simulate (leaf (d:=d)) U) st := by
  sorry
