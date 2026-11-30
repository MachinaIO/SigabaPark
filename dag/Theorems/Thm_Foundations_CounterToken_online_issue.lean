import Definitions.Def_Foundations_CounterToken

open Foundations SigabaNeo

theorem Foundations.CounterToken.online_issue (p : PRF.Params) (I : Impl PRF.sig) :
    (CounterToken.issue p I).cost ≤ CounterToken.bound p (I.machine PRF.Alg.eval).cost ∧
    ∀ (k : List Bool) (i : ℕ), k.length=p.keyLen →
    (CounterToken.issue p I).run (SigabaNeo.Lattices.Algo.toBits p.inLen i ++ k) =
      (PRF.eval p I k (SigabaNeo.Lattices.Algo.toBits p.inLen i)).map
      (fun z => Turing.MultiTapeTM.frame z ++ (SigabaNeo.Lattices.Algo.toBits p.inLen (i+1) ++ k)) := by
  sorry
