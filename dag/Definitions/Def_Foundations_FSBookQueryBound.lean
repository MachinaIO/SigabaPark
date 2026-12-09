import Definitions.Def_Foundations_FSNativeAdmission

/-! Equation (20.9) for separate proof and public-hash budgets. The cost uses
the Boolean checker itself, including its construction of the statement tag. -/
namespace Foundations.FSBookQueryBound
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming Probability FSClosedSimulation
open FSNativeAdmission MerkleBounds
open scoped ENNReal
def publicCost (q : Query) := if q.1=0 then 0 else 1
noncomputable def run (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (A : Machine 2) := experiment R p I (checker C A.time).M h A
def resources (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (A : Machine 2) :=
  (SigmaProtocol.paramsWord R p).length+A.cost+C.cost+(I.machine Alg.simulate).cost+p.chalLen+h.outLen+h.maxInput
theorem equation : ∃ K d : ℕ,∀ (R : Relation) (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) (C : Machine) (h : ROM.Params) (A : Machine 2)
    (w : Word) (qp qh : ℕ) (δ : ℝ≥0∞), Decides R C A.time → SpecialHVZK R p I →
    h.outLen=p.chalLen → Unpredictable (R:=R) p I δ →
    (∀ x y,R.rel x y → ∀ ts∈(commit p I x y).support,(address y ts.1).length≤h.maxInput) →
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost) (A.machine.runOracle A.time w) qp →
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) publicCost) (A.machine.runOracle A.time w) qh →
    (run R p I C h A).cost ≤ K*(resources R p I C h A+1)^d ∧
    CloseTo ((A.runWith (handler R p I h false) w empty).map Prod.fst) ((run R p I C h A).run w)
      ((qp : ℝ≥0∞)*((qp+qh : ℕ)*δ)) := by
  obtain ⟨K,d,security⟩ := FSClosedSimulation.security
  obtain ⟨k,e,tagCost⟩ := FSNativeAdmission.price
  let bound (z : ℕ) := 10*(z+k*(z+1)^e+1)
  have poly : Poly id (fun z => K*(bound z+1)^d) := by
    have one : Poly (id : ℕ → ℕ) (fun i => i) := linear (by intro z;dsimp;omega)
    dsimp only [bound]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow
  obtain ⟨K',d',totalCost⟩ := poly
  refine ⟨K',d',?_⟩
  intro R p I C h A w qp qh δ check hz len unpred fits pr ha
  let J := (checker C A.time).M
  let z := resources R p I C h A
  have total : (A.machine.runOracle A.time w).IsQueryBounded (qp+qh) :=
    (pr.add ha).of_le (by intro q;cases q with
      | inl _ => simp
      | inr q => by_cases zero : q.1=0 <;> simp [publicCost,proofCost,zero])
  have pair := security R p I J h A w (qp+qh) qp δ 0 (admission R C _ check) len unpred
    (fun x y xy c hc => by rw [hz.2 x y xy c hc];exact CloseTo.refl _) fits total pr
  refine ⟨pair.1.trans ((Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right ?_ 1) d)).trans (totalCost z)),?_⟩
  · have atime : A.time≤A.cost := by unfold Machine.cost;omega
    have le : A.time+C.cost≤z := by unfold z resources;omega
    have jc : J.cost≤k*(z+1)^e := (tagCost C _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right le 1) _))
    have jt := J.time_le_cost
    change FSSharedBudget.size (inputs R p I J h A)≤bound z
    dsimp only [FSSharedBudget.size,FSSharedBudget.pw,inputs,bound,z,resources] at *
    omega
  · simpa [run,J] using pair.2

end Foundations.FSBookQueryBound
