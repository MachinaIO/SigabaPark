import Definitions.Def_Foundations_SubsetSumCoinTape

open Foundations SigabaNeo SigabaNeo.Lattices.Algo SubsetSumDyadic

theorem Foundations.SubsetSumGenerator.joint_seed_machine (n q w t : ℕ) [NeZero q] (hw : 2*modulus n q ≤ 2^w) :
    (SubsetSumCoinTape.machine w (modulus n q) t).run [] =
      (residue n q t).map (fun z => toBits w z.val) ∧
    (SubsetSumCoinTape.machine w (modulus n q) t).cost ≤ SubsetSumCoinTape.budget w t := by
  sorry
