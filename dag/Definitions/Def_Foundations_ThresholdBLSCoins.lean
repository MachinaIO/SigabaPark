import Definitions.Def_Foundations_ThresholdBLSQuota
import Definitions.Def_Foundations_ThresholdBLSFixedMask
import Definitions.Def_Foundations_BLSSamplerLaw

/-! Explicit fair-coin loss for every scalar of a span mask or an independent accountable roster. -/
namespace Foundations.ThresholdBLSCoins
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSecurity ThresholdBLSRoster
open Probability.PMF
variable (P : Certified.Params) {J : Type} [Fintype J] [DecidableEq J]

noncomputable def coordinate (t : ℕ) := (BLSBoundedSampler.boundedFin P.val.q t).map (equiv P)
noncomputable def vector (t : ℕ) := pi (fun _ : J => coordinate P t)
noncomputable def survival (t : ℕ) : ℝ := 1-(1/2:ℝ)^t

theorem coordinate_mass (t : ℕ) (x : F P) :
    survival t*(uniformOfFintype (F P) x).toReal≤(coordinate P t x).toReal := by
  unfold coordinate survival
  rw [←uniformOfFintype_map_equiv (equiv P),map_equiv_apply,map_equiv_apply]
  exact BLSBoundedSampler.fin_mass ..

theorem vector_mass (t : ℕ) (r : J → F P) :
    survival t^Fintype.card J*(uniformOfFintype (J → F P) r).toReal≤(vector P t r).toReal := by
  classical
  have pos : 0≤survival t := by
    exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  rw [←pi_uniformOfFintype,vector,pi_apply,pi_apply,ENNReal.toReal_prod,ENNReal.toReal_prod]
  rw [←Finset.card_univ (α:=J),←Finset.prod_const (s:=Finset.univ),←Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg pos ENNReal.toReal_nonneg) (fun j _ => coordinate_mass P t (r j))

theorem event {Y : Type} (t : ℕ) (next : (J → F P) → PMF Y) (ok : Y → Prop) :
    survival t^Fintype.card J*prob ((uniformOfFintype (J → F P)).bind next) ok ≤
    prob ((vector P t).bind next) ok := by
  classical
  unfold prob
  rw [toOuterMeasure_bind_toReal,toOuterMeasure_bind_toReal,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (vector_mass P t r) ENNReal.toReal_nonneg

theorem span {M I : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
    (mat : I → ThresholdSpanSharing.Form (F P) (J → F P)) (packet : (I → W) → W)
    (L : Finset I) (denied : ¬ThresholdSpanSharing.accepts mat L) (A : Client P L) (t : ℕ) :
    ∃ u : J → F P,∀ Q, survival t^Fintype.card J*prob (game P code mat packet L A Q) (BLSMarking.eligible Q) ≤
      prob ((vector P t).bind (fun r => ordinary P code Q (ThresholdBLSFixedMask.client P mat packet L u r A)))
        (BLSMarking.eligible Q) := by
  obtain ⟨u,hz⟩ := ThresholdBLSEmbedding.hidden P mat L denied
  refine ⟨u,?_⟩
  intro Q
  rw [←reduction_law P code mat packet L u hz A Q,
      show reduction P mat packet L u A=ThresholdBLSPrefix.chooseClient (ProbComp.uniform (J → F P))
        (fun r => ThresholdBLSFixedMask.client P mat packet L u r A) from rfl,ThresholdBLSPrefix.mix,ProbComp.eval_uniform]
  exact event P t _ _

theorem accountable {M I : Type} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]
    (code : M ↪ W) (v : I) (threshold Q t : ℕ) (A : ThresholdBLSIndependent.Client I M P) :
    survival t ^ Fintype.card {i : I // i≠v} *
      prob ((pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind (fun H =>
        (uniformOfFintype (I → F P)).bind (fun a => ThresholdBLSIndependent.frame P code v threshold Q A a (field P ∘ H)))) (·=true) ≤
    prob ((vector P t).bind (fun r : ThresholdBLSIndependent.Rest P v =>
      ordinary P code Q (ThresholdBLSFraming.reduce P code v A (ThresholdBLSIndependent.split P v (0,r))))) (BLSMarking.eligible Q) := by
  have h := ThresholdBLSRoster.averaged P code v threshold Q A
  rw [ThresholdBLSQuota.fresh_event] at h
  let B := fun r : ThresholdBLSIndependent.Rest P v =>
    ThresholdBLSFraming.reduce P code v A (ThresholdBLSIndependent.split P v (0,r))
  change _ ≤ prob (ordinary P code Q (ThresholdBLSPrefix.chooseClient (ProbComp.uniform _) B)) _ at h
  rw [ThresholdBLSPrefix.mix,ProbComp.eval_uniform] at h
  apply (mul_le_mul_of_nonneg_left h _).trans (event P t (fun r => ordinary P code Q (B r)) _)
  exact pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) _

theorem exact_obstruction (bits : ℕ) (sample : Fin (2^bits) → Fin P.val.q) :
    (uniformOfFintype (Fin (2^bits))).map sample ≠ uniformOfFintype (Fin P.val.q) := by
  intro exactLaw
  let c := Nat.card {w // sample w=0}
  have mass := congrArg (fun d : PMF (Fin P.val.q) => (d 0).toReal) exactLaw
  simp only [uniformOfFintype_map_apply,uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_div,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,Nat.cast_pow,Nat.cast_ofNat] at mass
  change (c : ℝ)/(2:ℝ)^bits = (P.val.q : ℝ)⁻¹ at mass
  have hq : 0<(P.val.q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne P.val.q))
  field_simp at mass
  have eqn : c*P.val.q=2^bits := by exact_mod_cast mass
  have dvd : P.val.q ∣ 2^bits := ⟨c,by rw [←eqn,Nat.mul_comm]⟩
  exact (Nat.not_le_of_lt (ThresholdBLSTwistField.two_lt_q P))
    (Nat.le_of_dvd (by decide) ((prime P).out.dvd_of_dvd_pow dvd))

end Foundations.ThresholdBLSCoins
