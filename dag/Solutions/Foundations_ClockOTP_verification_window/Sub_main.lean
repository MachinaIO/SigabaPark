import Definitions.Def_Foundations_ClockOTP

open Foundations Cslib Cslib.Probability

theorem solution {Y : Type} [DecidableEq Y]
    (f : ℕ → Y) (t token c seen : ℕ) (s : ClockOTP.History Y) (v : Y) :
    ((ClockOTP.slot t-c ≤ ClockOTP.slot token) → (ClockOTP.slot token ≤ ClockOTP.slot t+c) →
      ClockOTP.fresh (ClockOTP.slot t) c s (ClockOTP.issue f token) = true →
      (ClockOTP.check f t c s (ClockOTP.issue f token)).1 = true) ∧
    ((seen,v) ∈ s → ClockOTP.slot t ≤ seen+2*c → (ClockOTP.check f t c s v).1 = false) ∧
    (ClockOTP.test t c s v).IsQueryBounded (2*c+1) ∧
    OracleComp.interpret (fun j => PMF.pure (f j)) (ClockOTP.test t c s v) = PMF.pure (ClockOTP.check f t c s v).1 := by
  refine ⟨fun lo hi h => ?_, ClockOTP.replay f t c seen s v, ClockOTP.query_spec ..⟩
  rw [ClockOTP.honest f token t c s lo hi h]
