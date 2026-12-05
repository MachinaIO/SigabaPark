import Definitions.Def_Foundations_PrimeShamir
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Boneh–Shoup Construction 22.2, Theorems 22.13–22.14 and Lemma 22.15.
Each scalar row is a linear form on the secret coordinate and the random
coordinates. A party holding several rows observes their tuple; a coalition
is represented by the finite set of all rows it holds. -/
namespace Foundations.ThresholdSpanSharing
open Cslib.Probability.PMF
variable {F R I : Type} [Field F] [AddCommGroup R] [Module F R] [Fintype R]

abbrev Form (F R : Type) [Field F] [AddCommGroup R] [Module F R] := (F × R) →ₗ[F] F

def accepts (M : I → Form F R) (J : Finset I) :=
  LinearMap.fst F F R ∈ Submodule.span F (Set.range (fun j : J => M j))

noncomputable def view (M : I → Form F R) (J : Finset I) (a : F) : PMF (J → F) :=
  (uniformOfFintype R).map fun r => fun j => M j (a,r)

theorem reconstruct (M : I → Form F R) (J : Finset I) (h : accepts M J) :
    ∃ c : J → F, ∀ a r, (∑ j, c j * M j (a,r)) = a := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
  refine ⟨c,fun a r => ?_⟩
  simpa [LinearMap.sum_apply] using congrArg (fun f : Form F R => f (a,r)) hc

theorem invisible_direction (M : I → Form F R) (J : Finset I) (h : ¬ accepts M J) :
    ∃ u : R, ∀ j : J, M j (1,u)=0 := by
  classical
  have hn : ¬ (⨅ j : J, LinearMap.ker (M j)) ≤ LinearMap.ker (LinearMap.fst F F R) :=
    fun hk => h (mem_span_of_iInf_ker_le_ker hk)
  obtain ⟨v,hv,hv'⟩ := SetLike.not_le_iff_exists.mp hn
  have hne : v.1 ≠ 0 := hv'
  refine ⟨v.1⁻¹ • v.2,fun j => ?_⟩
  have hzero : M j v = 0 := ((Submodule.mem_iInf _).mp hv) j
  have eqv : v.1⁻¹ • v = (1,v.1⁻¹ • v.2) := Prod.ext (inv_mul_cancel₀ hne) rfl
  rw [← eqv,map_smul,hzero,smul_zero]

def shear (u : R) : (F × R) ≃ₗ[F] (F × R) where
  toFun v := (v.1,v.2+v.1 • u)
  invFun v := (v.1,v.2-v.1 • u)
  left_inv v := by simp
  right_inv v := by simp
  map_add' x y := by ext <;> simp [add_smul,add_comm,add_assoc,add_left_comm]
  map_smul' a x := by ext <;> simp [smul_add,smul_smul]

def fiberEquiv (e : (F × R) ≃ₗ[F] (F × R)) (h : ∀ v, (e v).1=v.1) (a : F) : R ≃ R where
  toFun r := (e (a,r)).2
  invFun r := (e.symm (a,r)).2
  left_inv r := by
    have ht : (a,(e (a,r)).2) = e (a,r) := Prod.ext (h (a,r)).symm rfl
    change (e.symm (a,(e (a,r)).2)).2=r
    rw [ht,e.symm_apply_apply]
  right_inv r := by
    have hh := h (e.symm (a,r))
    rw [e.apply_symm_apply] at hh
    have ht : (a,(e.symm (a,r)).2) = e.symm (a,r) := Prod.ext hh rfl
    change (e (a,(e.symm (a,r)).2)).2=r
    rw [ht,e.apply_symm_apply]

theorem basis_change (M : I → Form F R) (J : Finset I) (e : (F × R) ≃ₗ[F] (F × R))
    (h : ∀ v, (e v).1=v.1) (a : F) :
    view (fun i => (M i).comp e.toLinearMap) J a = view M J a := by
  have he := uniformOfFintype_map_equiv (fiberEquiv e h a)
  unfold view
  conv_rhs => rw [← he,PMF.map_comp]
  congr 1
  funext r j
  exact congrArg (M j) (Prod.ext (h _) rfl)

theorem independent_basis (M : I → Form F R) (J : Finset I) (h : ¬ accepts M J) :
    ∃ e : (F × R) ≃ₗ[F] (F × R), (∀ v, (e v).1=v.1) ∧
      (∀ j : J, M j (e (1,0))=0) ∧
      ∀ (S : Finset I) a, view (fun i => (M i).comp e.toLinearMap) S a = view M S a := by
  obtain ⟨u,hu⟩ := invisible_direction M J h
  refine ⟨shear u,fun _ => rfl,fun j => ?_,fun S a => basis_change M S _ (fun _ => rfl) a⟩
  simpa [shear] using hu j

theorem privacy (M : I → Form F R) (J : Finset I) (h : ¬ accepts M J) (a b : F) :
    view M J a = view M J b := by
  obtain ⟨e,_,zero,he⟩ := independent_basis M J h
  rw [← he J a,← he J b]
  unfold view
  congr 1
  funext r j
  let f := (M j).comp e.toLinearMap
  have hf : f (1,0)=0 := zero j
  have eqv (x : F) : (x,r) = x • (1,(0:R))+(0,r) := by simp
  change f (a,r) = f (b,r)
  rw [eqv a,eqv b,map_add,map_add,map_smul,map_smul,hf,smul_zero,smul_zero]

end Foundations.ThresholdSpanSharing
