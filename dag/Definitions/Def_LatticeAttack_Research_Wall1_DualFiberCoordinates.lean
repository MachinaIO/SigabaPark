import Definitions.Def_LatticeAttack_Research_Wall1_DualFiberLattice

set_option autoImplicit true

/-! Affine integer coordinates for all finite dual fibers. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Finset Submodule Module
open scoped Classical

/-- The Euclidean integer lift is injective. -/
theorem dualLift_injective : Function.Injective dualLift := by
  intro u v h
  ext k
  have hk := congrArg (fun x : EuclideanSpace ℝ (Fin 7) ↦ x k) h
  change (u k : ℝ) = (v k : ℝ) at hk
  exact_mod_cast hk

/-- Equal residuals leave exactly the parallel difference. -/
theorem dualParallel_difference (b : Fin 3 → Fin 7 → ℤ) (u v : Fin 7 → ℤ)
    (h : dualResidual b u = dualResidual b v) :
    dualParallel b u = dualParallel b v + dualLift (u-v) := by
  have he : dualLift (u-v) = dualLift u - dualLift v := dualLiftLinear.map_sub u v
  change dualLift u - dualParallel b u = dualLift v - dualParallel b v at h
  rw [he]
  calc
    _ = dualLift u - (dualLift u - dualParallel b u) := by abel
    _ = dualLift u - (dualLift v - dualParallel b v) := congrArg (fun q ↦ dualLift u - q) h
    _ = _ := by abel

/-- A basis of the full fiber lattice supplies injective affine coordinates for
every finite residual fiber, without an additional representability premise. -/
theorem dual_fiber_coordinates
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (a : Basis (Fin 3) ℤ (dualFiberLattice p b))
    (F : Finset (Fin 7 → ℤ)) (hF : ∀ w ∈ F, w ∈ integerDual p)
    (z : EuclideanSpace ℝ (Fin 7)) (hz : z ∈ F.image (dualResidual b)) :
    ∃ v : EuclideanSpace ℝ (Fin 7),
    ∃ e : ↥(F.filter (fun w ↦ dualResidual b w = z)) → (Fin 3 → ℤ),
      Function.Injective e ∧ ∀ w,
        dualParallel b w.val = v + ∑ i, (e w i : ℝ) • (a i).val := by
  obtain ⟨w₀,hw₀,hz₀⟩ := mem_image.mp hz
  let T := F.filter (fun w ↦ dualResidual b w = z)
  have heq (w : T) : dualResidual b w.val = dualResidual b w₀ :=
    (mem_filter.mp w.property).2.trans hz₀.symm
  let d (w : T) : dualFiberLattice p b :=
    ⟨dualLift (w.val-w₀), dual_fiber_difference_mem p b w.val w₀
      (hF w.val (mem_filter.mp w.property).1) (hF w₀ hw₀) (heq w)⟩
  let e (w : T) (i : Fin 3) : ℤ := a.repr (d w) i
  refine ⟨dualParallel b w₀, e, ?_, ?_⟩
  · intro u v huv
    have hc : a.repr (d u) = a.repr (d v) := Finsupp.ext (congrFun huv)
    have hd := congrArg Subtype.val (a.repr.injective hc)
    change dualLift (u.val-w₀) = dualLift (v.val-w₀) at hd
    have hs := dualLift_injective hd
    exact Subtype.ext (sub_left_inj.mp hs)
  · intro w
    have hr := congrArg (fun q : dualFiberLattice p b ↦ q.val) (a.sum_repr (d w))
    have hs : (∑ i, (e w i : ℝ) • (a i).val) = dualLift (w.val-w₀) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, e, d,
        Int.cast_smul_eq_zsmul] using hr
    rw [hs]
    exact dualParallel_difference b w.val w₀ (heq w)

/-- Every finite dual family obeys the fiber-profile bound for any verified
orthogonal profile of a basis of its full fiber lattice. -/
theorem dual_gaussian_le_full_fiber_profile
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (a : Basis (Fin 3) ℤ (dualFiberLattice p b))
    (F : Finset (Fin 7 → ℤ)) (hF : ∀ w ∈ F, w ∈ integerDual p)
    {u : ℝ} (hu : 0 < u) (t : Fin 3 → EuclideanSpace ℝ (Fin 7))
    (pos : ∀ i, 0 < ‖t i‖)
    (diag : ∀ i, inner ℝ (t i) (a i).val = ‖t i‖^2)
    (orth : ∀ i j, i < j → inner ℝ (t j) (a i).val = 0) :
    (∑ w ∈ F, Real.exp (-u * ‖dualLift w‖^2)) ≤
      (∏ i, thetaFactor (u * ‖t i‖^2)) *
        ∑ z ∈ F.image (dualResidual b), Real.exp (-u * ‖z‖^2) := by
  apply dual_gaussian_le_fiber_profile b F hu (fun i ↦ (a i).val) t pos diag orth
  exact fun z hz ↦ dual_fiber_coordinates p b a F hF z hz

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_fiber_coordinates
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_gaussian_le_full_fiber_profile
