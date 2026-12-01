import Definitions.Def_Foundations_ThresholdBLSIndependent
import Definitions.Def_Foundations_ThresholdBLSSecurity

/-! Anti-framing with the ordinary BLS key distribution and the shared random oracle. -/
namespace Foundations.ThresholdBLSRoster
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSecurity ThresholdBLSIndependent
open Probability.PMF
variable (P : Certified.Params) {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
variable (code : M ↪ W)

def equiv : BLSGroupROM.Scalar P ≃ F P where
  toFun := field P
  invFun := ThresholdBLSLinear.scalar P
  left_inv := scalar_field P
  right_inv x := ZMod.natCast_zmod_val x

theorem equiv_apply (x : BLSGroupROM.Scalar P) : equiv P x=field P x := rfl

theorem averaged (v : I) (t Q : ℕ) (A : ThresholdBLSIndependent.Client I M P) :
    prob ((Probability.PMF.pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind (fun H =>
      (uniformOfFintype (I → F P)).bind (fun a => frame P code v t Q A a (field P ∘ H)))) (·=true) ≤
    prob (ThresholdBLSSecurity.ordinary P code Q (adversary P code v A)) success := by
  classical
  unfold ThresholdBLSSecurity.ordinary
  rw [PMF.bind_comm (BLSGroupROM.uniformScalar P)]
  unfold prob
  rw [toOuterMeasure_bind_toReal,toOuterMeasure_bind_toReal]
  apply Finset.sum_le_sum
  intro H _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have h := accountable P code v t Q A (field P ∘ H)
  unfold prob at h
  rw [←uniformOfFintype_map_equiv (equiv P),PMF.bind_map] at h
  have hf : ThresholdBLSLinear.scalar P ∘ (field P ∘ H)=H := funext fun _ => scalar_field P _
  simpa only [BLSGroupROM.uniformScalar,Function.comp_def,equiv_apply,ThresholdBLSIndependent.ordinary,scalar_field,hf,
    show ∀ a,(field P a).val=a.val from fun a => congrArg Fin.val (scalar_field P a)] using h

end Foundations.ThresholdBLSRoster
