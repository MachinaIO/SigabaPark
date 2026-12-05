import Definitions.Def_Foundations_FSBookQueryBound
import Definitions.Def_Foundations_FSRealBudget

/-! The two experiments of Theorem 20.3 on closed fair-coin machines. Both
experiments inline admission, the shared ROM, all subprotocols, and the guest.
Separate constants charge the real and simulated experiments. -/
namespace Foundations.FSPhysicalGames
open SigabaNeo Cslib Probability ROM SigmaProtocol FiatShamirROMProgramming
open scoped ENNReal
def width (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (A : Machine 2) :=
  A.time+(I.machine Alg.commit).time+(I.machine Alg.respond).time+(SigmaProtocol.paramsWord R p).length+h.outLen
def params (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (A : Machine 2) : FSSharedBudget.Inputs :=
  ⟨SigmaProtocol.paramsWord R p,p,I,C,h,width R p I h A,A⟩
def resources (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (A : Machine 2) :=
  FSBookQueryBound.resources R p I C h A+(I.machine Alg.commit).cost+(I.machine Alg.respond).cost
noncomputable def honest (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (A : Machine 2) := FSRealExecution.proverGame R p I C h (width R p I h A) A

theorem book : ∃ Kr dr Ks ds : ℕ,∀ (R : Relation) (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) (C : Machine) (h : ROM.Params) (A : Machine 2)
    (w : Word) (qp qh : ℕ) (δ : ℝ≥0∞), FSNativeAdmission.Decides R C A.time → SpecialHVZK R p I →
    h.outLen=p.chalLen → Unpredictable (R:=R) p I δ →
    (∀ x y,R.rel x y → ∀ ts∈(commit p I x y).support,(address y ts.1).length≤h.maxInput) →
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost) (A.machine.runOracle A.time w) qp →
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) FSBookQueryBound.publicCost) (A.machine.runOracle A.time w) qh →
    (honest R p I C h A).cost≤Kr*(2*resources R p I C h A+1)^dr ∧
    (FSBookQueryBound.run R p I C h A).cost≤Ks*(resources R p I C h A+1)^ds ∧
    CloseTo ((honest R p I C h A).run w) ((FSBookQueryBound.run R p I C h A).run w)
      ((qp : ℝ≥0∞)*((qp+qh : ℕ)*δ)) := by
  obtain ⟨Kr,dr,realCost⟩ := FSRealBudget.uniform
  obtain ⟨Ks,ds,ideal⟩ := FSBookQueryBound.equation
  refine ⟨Kr,dr,Ks,ds,?_⟩
  intro R p I C h A w qp qh δ ok hv len unpred fits pr ha
  have ⟨cost,dist⟩ := ideal R p I C h A w qp qh δ ok hv len unpred fits pr ha
  have ar : A.time≤A.cost := by unfold Machine.cost;omega
  have ht := (I.machine Alg.commit).time_le_cost
  have hz := (I.machine Alg.respond).time_le_cost
  have small : FSRealBudget.size (params R p I C h A)≤2*resources R p I C h A := by
    dsimp only [FSRealBudget.size,params,FSSharedBudget.pw,width,resources,FSBookQueryBound.resources]
    omega
  refine ⟨(realCost (params R p I C h A)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right small 1) _)),
    cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold resources;omega) _)),?_⟩
  rw [honest,FSRealExecution.complete p I C h _ A w ok (by unfold width;omega) (by unfold width;omega)
    (by unfold width;omega) (by unfold width;omega) (by unfold width;omega)]
  exact dist
end Foundations.FSPhysicalGames
