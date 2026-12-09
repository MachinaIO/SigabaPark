import Definitions.Def_Foundations_BonehBoyenSGOracle

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SGOracle
open SigabaNeo SigabaNeo.Lattices.Algo Cslib
open AdaptiveForgery

theorem solution {α : Type} (g : Group) (p : Signature.Params) (Q n : ℕ)
    (a b : Fin g.q) (hin : Sampler.width g.q=n) (f : Word → PMF Word)
    (P : ProbOracleComp Reply α) (j : Journal) :
    (ProbOracleComp.runWith (PRF.evalOracle n f) (client g p Q a b P j) ()).map Prod.fst =
      ProbOracleComp.runWith (oracle p Q (law g a b f)) P j := by
  apply Foundations.BonehBoyen.SGOracle.adaptive_prf <;> assumption
