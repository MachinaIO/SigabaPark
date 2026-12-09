import Definitions.Def_Foundations_SaltedTargetRelay

open Foundations Foundations.SaltedTargetRelay SigabaNeo Cslib

theorem Foundations.SaltedTargetRelay.planted_host_law {α : Type} (p : TCRHash.Params) (j : ℕ) (sign : W → W → ProbComp W)
    (A : ProbOracleComp Ch α) (l : Log) :
    ProbOracleComp.runWith (TCRHash.tcrOracle p) (relay p j sign A l.length) l[j]? =
      (ProbOracleComp.runWith (honest p sign) A l).map fun z => (z.1,z.2[j]?) := by
  sorry
