import Definitions.Def_Foundations_PRFOutputBlocksGenerator

open Foundations SigabaNeo Foundations.PRFOutputBlocks

theorem solution (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig)
    (t : ℕ) (e : Fin t ↪ (Fin p.inLen → Bool)) (hf : PRF.WellFormed p I) :
    let g := Generator.impl s p I t e
    PRG.cost g ≤ Generator.costBound s p I t ∧ PRG.WellFormed (params s p t) g ∧
    (∀ k : List Bool, k.length = p.keyLen → PRG.gen (params s p t) g k =
      collect p (PRF.eval p I k) (points e)) ∧
    (∀ A : Machine, oracleView s p t e A (PRF.realFun p I) =
        (PRG.realInstance (params s p t) g).bind A.run ∧
      oracleView s p t e A (PRF.idealFun p) =
        (PRG.idealInstance (params s p t)).bind A.run) := by
  refine ⟨Generator.machine_cost ..,Generator.wellFormed _ _ _ _ _ hf,Generator.run_generator s p I t e,?_⟩
  intro A
  rw [Generator.real_instance]
  exact exact_views ..
