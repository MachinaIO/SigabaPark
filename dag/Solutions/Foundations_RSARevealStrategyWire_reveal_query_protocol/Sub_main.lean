import Definitions.Def_Foundations_RSARevealStrategyWire

open Foundations Foundations.RSARevealStrategyWire SigabaNeo Cslib Foundations.RevealInversion

theorem solution {N n : ℕ} [NeZero n] (w : ℕ) (hw : n≤2^w) (A : Strategy (Fin N) (Z n) (Z n))
    (ys : Fin N → Z n) (o : Fin N → Option (Z n)) (t : ℕ) (log : Transcript (Fin N) (Z n)) :
    ProbOracleComp.runWith
      (fun (q : Fin 1 × (List Bool)) (_ : Unit) => PMF.pure (RSARevealRuntime.get q.2 0 (List.ofFn (fun i=>row w (o i))),()))
      (play w A ys t log) ()=PMF.pure (parseOutput w (run A ys o t log),()) := by
  exact Foundations.RSARevealStrategyWire.correct w hw A ys o t log
