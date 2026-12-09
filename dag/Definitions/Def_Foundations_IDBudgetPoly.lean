import Definitions.Def_Foundations_Merkle_ProgramBounds
/-! # Polynomial resource bounds for relation-indexed games
The index may contain arbitrary statement and witness types. -/
namespace Foundations.IDBudgetPoly
open HashSignU
universe u
variable {ι : Type u} {z : ι → ℕ}
def Poly (z f : ι → ℕ) := ∃ K D : ℕ, ∀ i, f i ≤ K*(z i+1)^D

theorem const (n : ℕ) : Poly z (fun _ => n) := ⟨n,0,fun _ => by simp⟩

theorem linear {f : ι → ℕ} (h : ∀ i, f i ≤ z i+1) : Poly z f :=
  ⟨1,1,fun i => by simpa using h i⟩

theorem Poly.of_le {f g : ι → ℕ} (h : Poly z g) (hh : ∀ i, f i ≤ g i) : Poly z f := by
  obtain ⟨K,D,h⟩ := h
  exact ⟨K,D,fun i => (hh i).trans (h i)⟩

theorem Poly.add {f g : ι → ℕ} (h : Poly z f) (j : Poly z g) : Poly z (fun i => f i+g i) := by
  obtain ⟨K,D,h⟩ := h; obtain ⟨L,E,j⟩ := j
  exact ⟨_,_,fun i => pb_add (by omega) (h i) (j i)⟩

theorem Poly.mul {f g : ι → ℕ} (h : Poly z f) (j : Poly z g) : Poly z (fun i => f i*g i) := by
  obtain ⟨K,D,h⟩ := h; obtain ⟨L,E,j⟩ := j
  exact ⟨_,_,fun i => pb_mul (h i) (j i)⟩

theorem Poly.pow {f : ι → ℕ} (h : Poly z f) (n : ℕ) : Poly z (fun i => f i^n) := by
  obtain ⟨K,D,h⟩ := h
  exact ⟨_,_,fun i => pb_pow n (h i)⟩

end Foundations.IDBudgetPoly
