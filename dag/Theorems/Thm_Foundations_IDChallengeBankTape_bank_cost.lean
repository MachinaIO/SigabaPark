import Definitions.Def_Foundations_IDChallengeBankTape

open SigabaNeo Cslib Foundations Foundations.IDChallengeBankTape Foundations.GlueP Foundations.ElGamalM Foundations.GGMHM SigabaNeo.Tape.Prog

/-- Physical challenge bank with ordered commitment logging and a quadratic cost bound. -/
theorem Foundations.IDChallengeBankTape.bank_cost (N h : ℕ) (hh : h≤N) : (machine N h).cost≤KM*(200*(N+1))^2 := by
  sorry
