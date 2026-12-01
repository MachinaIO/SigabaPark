import Definitions.Def_Foundations_IDChallengeBankTape

open SigabaNeo Cslib Foundations Foundations.IDNamedFork Foundations.IDChallengeBankTape

/-- Physical challenge bank with ordered commitment logging and a quadratic cost bound. -/
theorem solution (N h : ℕ) (q : W) (xs : List (C h)) (log : List W)
    (hh : h≤N) (hq : q.length≤N) (hr : (answers xs).length≤N) (hl : (history log).length≤N) :
    (machine N h).run (encodeTuple [q,answers xs,history log])=
      PMF.pure (encodeTuple [List.ofFn (xs.headD (fun _ => false)),answers xs.tail,history (log++[q])]) := by
  exact IDChallengeBankTape.law N h q xs log hh hq hr hl
