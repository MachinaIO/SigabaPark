import Definitions.Def_Foundations_RejectionFrozen

open SigabaNeo Cslib Foundations Foundations.RejectionGuess Foundations.RejectionRouter Foundations.AuthenticatedRejection Foundations.RejectionFrozen

theorem solution {α σ : Type} (p : Cipher.Params) (one b : Bool)
    (O : Fin 1 × W → StateT σ PMF W) (P : Program α) (cs : History) (j : ℕ) (u : σ) :
    (ProbOracleComp.runWith (relay p one b O) P ((cs,.inl j),u)).map extract =
      ProbOracleComp.runWith O (picker p one b P cs j) u := by
  exact equivalent p one b O P cs j u
