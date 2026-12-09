import Definitions.Def_Foundations_IDReplayNative

open SigabaNeo Cslib Foundations Foundations.IDReplayNative Foundations.IDNamedFork

/-- Uniform fixed-clock machine for saved-coin replay on all native oracle channels. -/
theorem solution {ops : ℕ} {S : Type} (A : Machine ops) (N : ℕ)
    (o : Fin ops × W → StateT S PMF W) (x b : W) (s : S) (len : (IDPairLoader.outer b x).length≤N) :
    (machine A N).runWith o (IDPairLoader.outer b x) s=
      ProbOracleComp.runWith o (A.machine.runCoins (fun op w => ProbOracleComp.query (op,w)) b x) s := by
  exact IDReplayNative.run A N o x b s len
