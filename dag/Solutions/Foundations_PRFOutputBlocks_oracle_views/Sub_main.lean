import Definitions.Def_Foundations_PRFOutputBlocksOracle

open Foundations SigabaNeo PRFOutputBlocks

theorem solution (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig)
    (t : ℕ) (e : Fin t ↪ (Fin p.inLen → Bool)) (A : Machine) :
    oracleView s p t e A (PRF.realFun p I) = (generated s p I t e).bind A.run ∧
    oracleView s p t e A (PRF.idealFun p) = (PRG.idealInstance (params s p t)).bind A.run := by
  exact exact_views s p I t e A
