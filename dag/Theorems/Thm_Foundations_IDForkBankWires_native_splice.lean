import Definitions.Def_Foundations_IDForkBankWires

open SigabaNeo Cslib Turing.MultiTapeTM Foundations Foundations.IDForkBankWires Foundations.IDNamedFork Foundations.IDChallengeBankTape

/-- Adaptive splicing of two ordinary challenge-bank inputs at the nominated unary position. -/
theorem Foundations.IDForkBankWires.native_splice {r h : ℕ} (j : Fin r) (v v' : Fin r → C h) :
    (stage r h).M.run (encodeTuple [unary j,answers (List.ofFn v),answers (List.ofFn v')])=
      PMF.pure (answers (List.ofFn (Probability.Forking.splice j v v'))) := by
  sorry
