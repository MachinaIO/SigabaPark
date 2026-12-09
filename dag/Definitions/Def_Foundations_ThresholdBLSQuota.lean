import Definitions.Def_Foundations_ThresholdBLSPrefix
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-! The ledger of every ordinary run meets the quota in the committed BLS forgery event. -/
namespace Foundations.ThresholdBLSQuota
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSecurity ThresholdBLSOracle
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)

theorem ledger (Q : ℕ) (a : BLSGroupROM.Scalar P) (H : M → BLSGroupROM.Scalar P)
    (A : ProbOracleComp Spec W) (s : W) (l : List M)
    (seen : (s,l)∈(ProbOracleComp.runWith (BLSForgery.handler P code Q a H) A []).support) : l.length≤Q := by
  apply ProbOracleComp.runWith_invariant _ (fun d : List M => d.length≤Q) _ A [] (by simp) s l seen
  intro q old oldok reply next hn
  unfold BLSForgery.handler at hn
  split at hn
  next => simp only [PMF.mem_support_pure_iff,Prod.mk.injEq] at hn;simpa [hn.2] using oldok
  next m =>
    split at hn
    · simp only [PMF.mem_support_pure_iff,Prod.mk.injEq] at hn;simpa [hn.2] using oldok
    · split at hn
      next h => simp only [PMF.mem_support_pure_iff,Prod.mk.injEq] at hn;rw [hn.2];simp;omega
      next => simp only [PMF.mem_support_pure_iff,Prod.mk.injEq] at hn;simpa [hn.2] using oldok

theorem fresh_event (Q : ℕ) (B : W → ProbOracleComp Spec W) :
    prob (ordinary P code Q B) ThresholdBLSIndependent.success=prob (ordinary P code Q B) (BLSMarking.eligible Q) := by
  classical
  unfold prob
  apply congrArg ENNReal.toReal
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext z
  refine and_congr_left fun hz => ?_
  obtain ⟨a,_,H,_,⟨w,l⟩,hl,e⟩ := (by simpa only [ordinary,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] using hz :
    ∃ a ∈ (BLSGroupROM.uniformScalar P).support,∃ H ∈ (Probability.PMF.pi (fun _ : M => BLSGroupROM.uniformScalar P)).support,
    ∃ o ∈ (ProbOracleComp.runWith (BLSForgery.handler P code Q a H) (B (P.val.g2 a.val)) []).support,
      BLSForgery.finish P code a H o.1 o.2=z)
  have bound := (List.toFinset_card_le l).trans (ledger P code Q a H _ _ _ hl)
  change ThresholdBLSIndependent.success z ↔ BLSMarking.eligible Q z
  rw [←e]
  unfold BLSForgery.finish
  repeat' split
  all_goals simp [ThresholdBLSIndependent.success,BLSMarking.eligible,bound]

end Foundations.ThresholdBLSQuota
