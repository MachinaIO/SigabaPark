import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

set_option autoImplicit true

/-! Finite counting when one coordinate lies in a parametrized fiber of the others. -/
noncomputable section
namespace SigabaNeo.Wall1.FiniteDependentTupleCount
open Finset
open scoped Classical

private theorem union_card_le {ι δ : Type*} [Fintype ι] [DecidableEq δ]
    (F : ι → Finset δ) (B : ℝ) (hB : ∀ i, ((F i).card : ℝ) ≤ B) :
    ((univ.biUnion F).card : ℝ) ≤ Fintype.card ι * B := by
  have h : (univ.biUnion F).card ≤ ∑ i, (F i).card := card_biUnion_le
  calc
    _ ≤ ∑ i, ((F i).card : ℝ) := by exact_mod_cast h
    _ ≤ ∑ _i : ι, B := sum_le_sum fun i _ ↦ hB i
    _ = _ := by simp

/-- A union bound over the exceptional coordinate, remaining tuple, and parameters.
The tuples need not be injective and the input map need not be injective. -/
theorem cardinal_le {α β P : Type*} [Fintype α] [Fintype P] (n : ℕ)
    (f : α → β) (g : Fin (n+1) → (Fin n → α) → P → β)
    (S : Finset (Fin (n+1) → α)) (B : ℝ)
    (hB : ∀ y, ((univ.filter fun a : α ↦ f a = y).card : ℝ) ≤ B)
    (hS : ∀ z ∈ S, ∃ j p, f (z j) = g j (Fin.removeNth j z) p) :
    (S.card : ℝ) ≤ (n+1) * (Fintype.card α : ℝ)^n * Fintype.card P * B := by
  let F (j : Fin (n+1)) (z : Fin n → α) (p : P) : Finset (Fin (n+1) → α) :=
    (univ.filter fun a : α ↦ f a = g j z p).image (fun a ↦ Fin.insertNth j a z)
  let U (j : Fin (n+1)) (z : Fin n → α) := univ.biUnion (F j z)
  let V (j : Fin (n+1)) := univ.biUnion (U j)
  have hsub : S ⊆ univ.biUnion V := by
    intro z hz
    obtain ⟨j,p,hp⟩ := hS z hz
    apply mem_biUnion.mpr
    refine ⟨j, mem_univ _, mem_biUnion.mpr ⟨Fin.removeNth j z, mem_univ _, ?_⟩⟩
    apply mem_biUnion.mpr
    refine ⟨p, mem_univ _, mem_image.mpr ⟨z j, mem_filter.mpr ⟨mem_univ _, hp⟩, ?_⟩⟩
    exact Fin.insertNth_self_removeNth j z
  have hF (j) (z) (p) : ((F j z p).card : ℝ) ≤ B := by
    have hi : (F j z p).card ≤ (univ.filter fun a : α ↦ f a = g j z p).card := card_image_le
    exact (Nat.cast_le.mpr hi).trans (hB _)
  have hU (j) (z) : ((U j z).card : ℝ) ≤ Fintype.card P * B :=
    union_card_le (F j z) B (hF j z)
  have hV (j) : ((V j).card : ℝ) ≤ Fintype.card (Fin n → α) * (Fintype.card P * B) :=
    union_card_le (U j) _ (hU j)
  have h := union_card_le V _ hV
  have hs : (S.card : ℝ) ≤ ((univ.biUnion V).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
  apply hs.trans
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    mul_assoc] using h

end SigabaNeo.Wall1.FiniteDependentTupleCount
#print axioms SigabaNeo.Wall1.FiniteDependentTupleCount.cardinal_le
