import Definitions.Def_LatticeAttack_Research_Wall1_AffineNormalCertificate
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit true

/-! Exact reindexing of all nontrivial affine parameters by the certified normal list. -/
noncomputable section
namespace SigabaNeo.Wall1.AffineNormalReindex
open Finset AffineNormalCertificate
open scoped Classical

/-- Canonical residues identify the nontrivial parameters with integers2 through3328. -/
theorem sum_nontrivial_eq_Ico (f : ZMod 3329 → ℝ) :
    (∑ t ∈ (univ : Finset (ZMod 3329)).filter (fun t ↦ t ≠ 0 ∧ t ≠ 1), f t) =
      ∑ n ∈ (Ico 2 3329 : Finset ℕ), f (n : ZMod 3329) := by
  have hval1 : (1 : ZMod 3329).val = 1 := ZMod.val_one'' (by decide)
  apply sum_bij (fun t _ ↦ t.val)
  · intro t ht
    rcases (mem_filter.mp ht).2 with ⟨ht0, ht1⟩
    have hv0 : t.val ≠ 0 := by
      intro hv
      apply ht0
      apply ZMod.val_injective 3329
      simpa only [ZMod.val_zero] using hv
    have hv1 : t.val ≠ 1 := by
      intro hv
      apply ht1
      apply ZMod.val_injective 3329
      simpa only [hval1] using hv
    exact mem_Ico.mpr ⟨by omega, ZMod.val_lt t⟩
  · intro t ht s hs he
    exact ZMod.val_injective 3329 he
  · intro n hn
    rcases mem_Ico.mp hn with ⟨hnlo, hnhi⟩
    have hv : (n : ZMod 3329).val = n := ZMod.val_natCast_of_lt hnhi
    have hn0 : (n : ZMod 3329) ≠ 0 := by
      intro he
      have h := congrArg ZMod.val he
      rw [hv, ZMod.val_zero] at h
      omega
    have hn1 : (n : ZMod 3329) ≠ 1 := by
      intro he
      have h := congrArg ZMod.val he
      rw [hv, hval1] at h
      omega
    exact ⟨(n : ZMod 3329), mem_filter.mpr ⟨mem_univ _, hn0, hn1⟩, hv⟩
  · intro t ht
    rw [ZMod.natCast_zmod_val]

private theorem sum_map_fst_of_parameters {l : List (ℕ × ℤ × ℤ)} {p : List ℕ}
    (h : l.map Prod.fst = p) (f : ZMod 3329 → ℝ) :
    (l.map (fun r : ℕ × ℤ × ℤ ↦ f (r.1 : ZMod 3329))).sum =
      (p.map (fun n : ℕ ↦ f (n : ZMod 3329))).sum := by
  rw [← h, List.map_map]
  rfl

/-- The certified list covers every nontrivial parameter once, with no computational shortcut. -/
theorem sum_nontrivial_eq_normals (f : ZMod 3329 → ℝ) :
    (∑ t ∈ (univ : Finset (ZMod 3329)).filter (fun t ↦ t ≠ 0 ∧ t ≠ 1), f t) =
      (normals.map (fun r : ℕ × ℤ × ℤ ↦ f (r.1 : ZMod 3329))).sum := by
  have hm := sum_map_fst_of_parameters (l := normals) (p := List.range' 2 3327)
    normals_parameters f
  calc
    _ = ∑ n ∈ (Ico 2 3329 : Finset ℕ), f (n : ZMod 3329) := sum_nontrivial_eq_Ico f
    _ = ((List.range' 2 3327).map (fun n : ℕ ↦ f (n : ZMod 3329))).sum := by
      simpa only [List.toFinset_range'_1, Nat.reduceAdd] using
        (List.sum_toFinset (fun n : ℕ ↦ f (n : ZMod 3329))
          (List.nodup_range' (s := 2) (n := 3327)))
    _ = _ := hm.symm

end SigabaNeo.Wall1.AffineNormalReindex
#print axioms SigabaNeo.Wall1.AffineNormalReindex.sum_nontrivial_eq_Ico
#print axioms SigabaNeo.Wall1.AffineNormalReindex.sum_nontrivial_eq_normals
