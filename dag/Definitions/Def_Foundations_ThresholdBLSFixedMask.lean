import Definitions.Def_Foundations_ThresholdBLSPrefix
import Definitions.Def_Foundations_ThresholdAuxiliaryKeys

/-! A fixed mask independent of the challenger's key and random oracle attains the averaged success bound. -/
namespace Foundations.ThresholdBLSFixedMask
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSOracle ThresholdBLSSecurity ThresholdBLSEmbedding
variable (P : Certified.Params) {I M R : Type} [Fintype M] [DecidableEq M]
variable [AddCommGroup R] [Module (F P) R] [Fintype R] (code : M ↪ W)

def client (mat : I → ThresholdSpanSharing.Form (F P) R) (packet : (I → W) → W)
    (J : Finset I) (u r : R) (A : Client P J) (pk : W) :=
  ProbOracleComp.simulate (translate P mat packet u r)
    (A pk (ThresholdBLSTwistWire.commit P mat pk u r) (fun j => offset P mat r j))

theorem mask (mat : I → ThresholdSpanSharing.Form (F P) R) (packet : (I → W) → W)
    (J : Finset I) (denied : ¬ThresholdSpanSharing.accepts mat J) (A : Client P J) (Q : ℕ) :
    ∃ u r : R, prob (game P code mat packet J A Q) ThresholdBLSIndependent.success ≤
      prob (ordinary P code Q (client P mat packet J u r A)) ThresholdBLSIndependent.success := by
  classical
  obtain ⟨u,hz⟩ := hidden P mat J denied
  have law := reduction_law P code mat packet J u hz A Q
  rw [←law,show reduction P mat packet J u A=ThresholdBLSPrefix.chooseClient (ProbComp.uniform R)
      (fun r => client P mat packet J u r A) from rfl,ThresholdBLSPrefix.mix,ProbComp.eval_uniform]
  let win := fun r => (ordinary P code Q (client P mat packet J u r A)).map (fun z => decide (ThresholdBLSIndependent.success z))
  obtain ⟨r,_,hr⟩ := ThresholdAuxiliaryKeys.fix_win (Probability.PMF.uniformOfFintype R) (Set.toFinite _) win
  refine ⟨u,r,?_⟩
  unfold win at hr
  rw [←PMF.map_bind] at hr
  simpa only [prob,PMF.toOuterMeasure_map_apply,Set.preimage,Set.mem_setOf_eq,decide_eq_true_eq] using hr

end Foundations.ThresholdBLSFixedMask
