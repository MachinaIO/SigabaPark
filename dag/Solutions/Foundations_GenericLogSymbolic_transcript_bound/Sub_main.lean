import Definitions.Def_Foundations_GenericLogSymbolic

open Foundations SigabaNeo

theorem solution
    {q : ℕ} [Fact q.Prime] {S : Type} [Fintype S] [DecidableEq S]
    (e : ZMod q ↪ S) (A : GenericLogLazy.Adv q S) (T : ℕ)
    (hA : ∀ g u, (A g u).IsQueryBounded T) :
    GenericLog.symbolicGame (GenericLogSymbolic.transcript e A) true ≤
      (((3*T+2).choose 2 + 1 : ℕ) : ENNReal) / q := by
  exact GenericLogSymbolic.symbolicBound e A T hA
