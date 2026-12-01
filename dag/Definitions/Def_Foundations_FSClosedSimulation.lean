import Definitions.Def_Foundations_FSSharedBudget

/-! Boneh–Shoup Theorem 20.3 (p. 836). A closed adaptive simulator on fair
coin tapes realizes the statement-only programmable-ROM experiment. An explicit
admission machine implements the experiment's validity check on proof requests. -/
namespace Foundations.FSClosedSimulation
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming Probability
open FSSharedDispatcher FSSharedExecution
open scoped ENNReal
def inputs (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (A : Machine 2) : FSSharedBudget.Inputs :=
  ⟨SigmaProtocol.paramsWord R p,p,I,C,h,C.time+(SigmaProtocol.paramsWord R p).length+p.chalLen+h.outLen,A⟩
noncomputable def experiment (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (A : Machine 2) :=
  simulator R p I C h (inputs R p I C h A).n A
theorem security : ∃ K d : ℕ,∀ (R : Relation) (p : SigmaProtocol.Params)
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
  obtain ⟨K,d,bound⟩ := FSSharedBudget.uniform
  refine ⟨K,d,?_⟩
  intro R p I C h A w Q k δ η hc len unpred approx fits qb pb
  refine ⟨bound (inputs R p I C h A),?_⟩
  rw [experiment,FSSharedExecution.complete p I C h _ A w hc (by simp [inputs] <;> omega)
    (by simp [inputs] <;> omega) (by simp [inputs] <;> omega) (by simp [inputs] <;> omega)]
  exact (transcript_error R p I h len δ unpred η approx fits A w Q k qb pb).map _

end Foundations.FSClosedSimulation
