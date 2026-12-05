import Definitions.Def_Foundations_BLSExchangeRawCost
import CslibFrontier.Probability.PMF.Bind
/-! # End-to-end optimistic escrow extraction on the certified co-CDH challenger
The mask-conditioned extractor is an explicit tape machine. Averaging the
two scalar masks supplies a fixed pair attaining the honest extraction
probability; the cost theorem holds uniformly over all choices. -/
namespace Foundations.BLSExchangeClosed
open SigabaNeo Cslib Pairing BLSExchangeRawCost BLSExchangeRawLaw BLSAggregateWire BLSGroupROM
variable (P : Certified.Params)
abbrev K := ZMod P.val.q
def liftScalar (x : Scalar P) : K P := x.val
theorem value (x : Scalar P) : (liftScalar P x).val=x.val := by simp [liftScalar,ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt]
noncomputable def mark (A : Machine) (a b t r : K P) :=
  (A.run (packet P a b t r)).map (fun w => decide (w=group P (a*b)))
noncomputable def honest (A : Machine) := (uniformScalar P).bind fun a => (uniformScalar P).bind fun b =>
  (Probability.PMF.uniformOfFintype (K P × K P)).bind fun tr =>
    mark P A (liftScalar P a) (liftScalar P b) tr.1 tr.2
open Classical in
noncomputable def solved (M : Machine) :=
  (Pairing.coCDHLaw P.val).bind fun (w,S) => (M.run w).map fun v => decide (v∈S)
theorem instance_run (d u : K P) (A : Machine) (a b : Scalar P) :
    (solver P d u A).run (P.val.g1 a.val ++ P.val.g2 a.val ++ P.val.g1 b.val) =
      A.run (packet P (liftScalar P a) (liftScalar P b) (liftScalar P a+d) (u-liftScalar P b)) := by
  have h := instance_law P (liftScalar P a) (liftScalar P b) d u
  simp only [group,BLSExchangeRawStages.g2,value] at h
  rw [solver,Machine.run_andThenLin,h,PMF.pure_bind]
theorem conditioned (d u : K P) (A : Machine) :
    solved P (solver P d u A) = (uniformScalar P).bind fun a => (uniformScalar P).bind fun b =>
      mark P A (liftScalar P a) (liftScalar P b) (liftScalar P a+d) (u-liftScalar P b) := by
  classical
  unfold solved Pairing.coCDHLaw
  simp only [BLSReference.scalar_law,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
    PMF.bind_bind,PMF.pure_bind,PMF.bind_map,Function.comp_def]
  apply congrArg (PMF.bind (uniformScalar P))
  funext a
  apply congrArg (PMF.bind (uniformScalar P))
  funext b
  simp only [instance_run,mark]
  have e : group P (liftScalar P a * liftScalar P b)=P.val.g1 (a.val*b.val%P.val.q) := by
    simp only [group,ZMod.val_mul,value]
  simp [e]
theorem average (A : Machine) :
    (Probability.PMF.uniformOfFintype (K P × K P)).bind (fun du => solved P (solver P du.1 du.2 A))=honest P A := by
  simp only [conditioned,honest]
  rw [PMF.bind_comm _ (uniformScalar P)]
  apply congrArg (PMF.bind (uniformScalar P))
  funext a
  rw [PMF.bind_comm _ (uniformScalar P)]
  apply congrArg (PMF.bind (uniformScalar P))
  funext b
  have eq := BLSExchangeSimulation.distributed P (liftScalar P a) (liftScalar P b)
  conv_rhs => rw [←eq,PMF.bind_map]
  rfl
theorem secure : ∃ C e : ℕ, ∀ (P : Certified.Params) (A : Machine), ∃ M : Machine,
    honest P A true ≤ solved P M true ∧
    M.cost ≤ C*((P.val.curve.width+P.val.q.log2+(CurveScalar.machine P.val.curve P.val.q.log2).bound+
      (ThresholdBLSTwistAdd.machine P).bound+A.cost)+1)^e := by
  obtain ⟨C,e,h⟩ := uniform
  refine ⟨C,e,fun P A => ?_⟩
  obtain ⟨du,_,best⟩ := Probability.PMF.exists_bind_apply_le (Probability.PMF.uniformOfFintype (K P × K P))
    (fun du => solved P (solver P du.1 du.2 A)) true
  rw [average] at best
  exact ⟨_,best,h P du.1 du.2 A⟩
end Foundations.BLSExchangeClosed
