import Definitions.Def_Foundations_FSClosedSimulation

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming Probability
open FSSharedDispatcher FSSharedExecution
open scoped ENNReal
open Foundations.FSClosedSimulation

theorem Foundations.FSClosedSimulation.adaptive_zero_knowledge  : ∃ K d : ℕ,∀ (R : Relation) (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) (C : Machine) (h : ROM.Params) (A : Machine 2)
    (w : Word) (Q k : ℕ) (δ η : ℝ≥0∞),
    Admission R C A.time → h.outLen=p.chalLen → Unpredictable (R:=R) p I δ →
    (∀ x y,R.rel x y → ∀ c,IsChal p c → CloseTo (honestGiven p I x y c) (simulate p I y c) η) →
    (∀ x y,R.rel x y → ∀ ts∈(commit p I x y).support,(address y ts.1).length≤h.maxInput) →
    (A.machine.runOracle A.time w).IsQueryBounded Q →
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost) (A.machine.runOracle A.time w) k →
    (experiment R p I C h A).cost≤K*(FSSharedBudget.size (inputs R p I C h A)+1)^d ∧
    CloseTo ((A.runWith (handler R p I h false) w empty).map Prod.fst)
      ((experiment R p I C h A).run w) (k*(Q*δ+η)) := by
  sorry
