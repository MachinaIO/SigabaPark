import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit true

/-! Exact counting of an affine slice of a finite-dimensional vector space. -/
noncomputable section
namespace SigabaNeo.Wall1.AffineFiberCard

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Translation by a point of a linear fiber identifies that fiber with the kernel. -/
def fiberEquivKer (f : V →ₗ[K] K) (b : K) (a : V) (ha : f a = b) :
    {x : V // f x = b} ≃ LinearMap.ker f where
  toFun x := ⟨x.1 - a, by simp [LinearMap.mem_ker, x.2, ha]⟩
  invFun x := ⟨x.1 + a, by simp [map_add, ha, LinearMap.mem_ker.mp x.2]⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp

/-- A linear functional attaining one has fibers of cardinality q to dimension minus one. -/
theorem card_fiber [Module.Finite K V] (f : V →ₗ[K] K)
    (a : V) (ha : f a = 1) (b : K) :
    Nat.card {x : V // f x = b} = Nat.card K ^ (Module.finrank K V - 1) := by
  have hsurj : Function.Surjective f := by
    intro y
    exact ⟨y • a, by simp [ha]⟩
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hr
  have hk : Module.finrank K (LinearMap.ker f) = Module.finrank K V - 1 := by omega
  rw [Nat.card_congr (fiberEquivKer f b (b • a) (by simp [ha])),
    Module.natCard_eq_pow_finrank (K := K), hk]

/-- An augmented row span has exactly q^(r-1) vectors whose distinguished coordinate is one. -/
theorem card_coordinate_slice {ι : Type*} [Fintype ι]
    (S : Submodule K (ι → K)) (i : ι) (a : S) (ha : a.1 i = 1) :
    Nat.card {x : S // x.1 i = 1} =
      Nat.card K ^ (Module.finrank K S - 1) := by
  let f : S →ₗ[K] K := (LinearMap.proj i).comp S.subtype
  exact card_fiber f a ha 1

/-- Injectively encoded extension candidates satisfy the dimension-sensitive slice bound. -/
theorem card_candidates_le [Finite K] {ι C : Type*} [Fintype ι]
    (S : Submodule K (ι → K)) (i : ι) (a : S) (ha : a.1 i = 1)
    (encode : C → S) (hinj : Function.Injective encode)
    (hcoord : ∀ c, (encode c).1 i = 1) :
    Nat.card C ≤ Nat.card K ^ (Module.finrank K S - 1) := by
  let e : C → {x : S // x.1 i = 1} := fun c ↦ ⟨encode c, hcoord c⟩
  have he : Function.Injective e := by
    intro c d h
    exact hinj (congrArg Subtype.val h)
  calc
    Nat.card C ≤ Nat.card {x : S // x.1 i = 1} :=
      Nat.card_le_card_of_injective e he
    _ = _ := card_coordinate_slice S i a ha

end SigabaNeo.Wall1.AffineFiberCard
#print axioms SigabaNeo.Wall1.AffineFiberCard.card_fiber
#print axioms SigabaNeo.Wall1.AffineFiberCard.card_coordinate_slice
#print axioms SigabaNeo.Wall1.AffineFiberCard.card_candidates_le
