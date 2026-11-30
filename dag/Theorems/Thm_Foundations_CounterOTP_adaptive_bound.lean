import Definitions.Def_Foundations_CounterOTP

open Foundations Cslib Cslib.Probability

theorem Foundations.CounterOTP.adaptive_bound {Y : Type} [DecidableEq Y] [Fintype Y] [Nonempty Y]
    {N l b : ℕ} (hn : 0<N) (coins : PMF (CounterOTP.Policy Y))
    (bounded : ∀ P∈coins.support, CounterOTP.Budget P l b) (cap : l<N)
    (μ : PMF (Fin N → Y)) (ε : ENNReal)
    (prf : ∀ D : OracleComp (fun _ : Fin N => Y) Bool, D.IsQueryBounded (l+1) →
      CounterOTP.oracleWin μ D true ≤ CounterOTP.oracleWin (PMF.uniformOfFintype (Fin N → Y)) D true + ε) :
    CounterOTP.game hn μ coins true ≤ b / (Fintype.card Y : ENNReal) + ε := by
  sorry
