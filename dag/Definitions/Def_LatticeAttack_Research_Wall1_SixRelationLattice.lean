import Definitions.Def_LatticeAttack_Research_Wall1_SixRelationTheta
import Mathlib.Data.ZMod.Basic

set_option autoImplicit true

/-! Exact integer parametrization of the equal-coefficient congruence relation. -/
noncomputable section
namespace SigabaNeo.Wall1.SixRelationLattice
open Finset
variable (q : ℕ) [NeZero q]

abbrev Relation := {v : Fin 6 → ℤ // (∑ i, (v i : ZMod q)) = 0}

def encode (c : Fin 6 → ℤ) : Relation q :=
  ⟨![c 0,c 1,c 2,c 3,c 4,(q:ℤ)*c 5-c 0-c 1-c 2-c 3-c 4], by
    simp [Fin.sum_univ_succ]⟩

lemma encode_injective : Function.Injective (encode q) := by
  intro c d h
  have hv := congrArg Subtype.val h
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  have h3 := congrFun hv 3
  have h4 := congrFun hv 4
  have h5 := congrFun hv 5
  simp only [encode, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hlast : c 5 = d 5 := by
    apply mul_left_cancel₀ hq
    linarith
  funext i
  fin_cases i <;> assumption

lemma encode_surjective : Function.Surjective (encode q) := by
  intro v
  have hd : (q : ℤ) ∣ ∑ i, v.val i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    simpa only [Int.cast_sum] using v.property
  obtain ⟨k, hk⟩ := hd
  refine ⟨![v.val 0,v.val 1,v.val 2,v.val 3,v.val 4,k], ?_⟩
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [encode]
  simp [Fin.sum_univ_succ] at hk
  linarith

/-- Each congruence solution has exactly one integer coordinate vector. -/
def coordinatesEquiv : (Fin 6 → ℤ) ≃ Relation q :=
  Equiv.ofBijective (encode q) ⟨encode_injective q, encode_surjective q⟩

lemma encode_energy (c : Fin 6 → ℤ) :
    (∑ i, (((encode q c).val i : ℤ) : ℝ)^2) =
      (c 0 : ℝ)^2+(c 1 : ℝ)^2+(c 2 : ℝ)^2+
        (c 3 : ℝ)^2+(c 4 : ℝ)^2+
        ((q:ℝ)*(c 5 : ℝ)-c 0-c 1-c 2-c 3-c 4)^2 := by
  simp [encode, Fin.sum_univ_succ]
  ring

lemma relation_summable {β : ℝ} (hβ : 0 < β) :
    Summable (fun v : Relation q ↦ Real.exp (-β * ∑ i, (v.val i : ℝ)^2)) := by
  apply (coordinatesEquiv q).summable_iff.mp
  change Summable (fun c ↦ Real.exp (-β * ∑ i, ((encode q c).val i : ℝ)^2))
  simp_rw [encode_energy]
  simpa only [SixRelationTheta.span_norm_sq] using
    (SixRelationTheta.theta_bound (q := (q : ℝ))
      (Nat.cast_pos.mpr (NeZero.pos q)) hβ).1

/-- The theta product bounds the sum over all integer congruence solutions. -/
theorem relation_theta_bound {β : ℝ} (hβ : 0 < β) :
    (∑' v : Relation q, Real.exp (-β * ∑ i, (v.val i : ℝ)^2)) ≤
      thetaFactor (2*β) * thetaFactor (3*β/2) * thetaFactor (4*β/3) *
        thetaFactor (5*β/4) * thetaFactor (6*β/5) * thetaFactor (β*(q:ℝ)^2/6) := by
  rw [← (coordinatesEquiv q).tsum_eq]
  change (∑' c, Real.exp (-β * ∑ i, ((encode q c).val i : ℝ)^2)) ≤ _
  simp_rw [encode_energy]
  exact SixRelationTheta.coordinate_theta_bound
    (Nat.cast_pos.mpr (NeZero.pos q)) hβ

/-- Every finite injectively enumerated collection of congruence solutions satisfies the bound. -/
theorem finite_relation_theta_bound {α : Type*} [Fintype α] {β : ℝ} (hβ : 0 < β)
    (e : α → Relation q) (he : Function.Injective e) :
    (∑ a, Real.exp (-β * ∑ i, ((e a).val i : ℝ)^2)) ≤
      thetaFactor (2*β) * thetaFactor (3*β/2) * thetaFactor (4*β/3) *
        thetaFactor (5*β/4) * thetaFactor (6*β/5) * thetaFactor (β*(q:ℝ)^2/6) := by
  classical
  let f (v : Relation q) := Real.exp (-β * ∑ i, (v.val i : ℝ)^2)
  have hsum : (∑ a, f (e a)) = ∑ v ∈ univ.image e, f v := by
    rw [sum_image]
    exact fun a _ b _ hab ↦ he hab
  change (∑ a, f (e a)) ≤ _
  rw [hsum]
  exact ((relation_summable q hβ).sum_le_tsum _
    (fun _ _ ↦ (Real.exp_pos _).le)).trans (relation_theta_bound q hβ)

end SigabaNeo.Wall1.SixRelationLattice
#print axioms SigabaNeo.Wall1.SixRelationLattice.coordinatesEquiv
#print axioms SigabaNeo.Wall1.SixRelationLattice.relation_theta_bound

#print axioms SigabaNeo.Wall1.SixRelationLattice.finite_relation_theta_bound
