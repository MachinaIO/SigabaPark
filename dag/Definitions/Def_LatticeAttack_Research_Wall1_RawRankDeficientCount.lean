import Definitions.Def_LatticeAttack_Research_Wall1_RawFactorialRankSum
import Definitions.Def_LatticeAttack_Research_Wall1_AffineRankDeficiency
import Definitions.Def_LatticeAttack_Research_Wall1_FiniteDependentTupleCount

set_option autoImplicit true

/-! A finite-fiber bound for all augmented-rank-deficient raw ordered tuples. -/
noncomputable section
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset ControlledPlane QaryMembership AffineGraphMoments OrderedFiberTuples
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- Ordered distinct-candidate tuples with deficient augmented-input rank. -/
def rawRankDeficientTuples {k : ℕ} (T : Finset (Candidate k)) (h : ℕ) :
    Finset (orderedTuples T h) :=
  univ.filter fun e ↦ (inputRows (fun i ↦ rawAffinePoint (e i).val)).rank < h

private theorem subtype_input_fiber_card {k : ℕ} (T : Finset (Candidate k))
    (y : Fin k → ZMod 3329) :
    ((univ : Finset T).filter fun a ↦ reduce 3329 a.val.2 = y).card =
      (T.filter fun a ↦ reduce 3329 a.2 = y).card := by
  apply card_bij (fun a _ ↦ a.val)
  · intro a ha
    exact mem_filter.mpr ⟨a.property, (mem_filter.mp ha).2⟩
  · intro a ha b hb he
    exact Subtype.ext he
  · intro a ha
    refine ⟨⟨a, (mem_filter.mp ha).1⟩, ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩

private theorem sum_erase_eq_succAbove {M : Type*} [AddCommGroup M]
    {n : ℕ} (j : Fin (n+1)) (f : Fin (n+1) → M) :
    (∑ i ∈ univ.erase j, f i) = ∑ i : Fin n, f (j.succAbove i) := by
  have hh := sum_erase_add univ f (mem_univ j)
  rw [Fin.sum_univ_succAbove f j] at hh
  exact add_right_cancel (hh.trans (add_comm _ _))

/-- A deficient tuple has one coordinate in a parametrized reduced-input fiber.
This union bound does not require centeredness or distinctness of the inputs. -/
theorem raw_rank_deficient_card_le {k : ℕ} (T : Finset (Candidate k)) (n : ℕ)
    (B : ℝ)
    (hB : ∀ y : Fin k → ZMod 3329,
      ((T.filter fun z ↦ reduce 3329 z.2 = y).card : ℝ) ≤ B) :
    ((rawRankDeficientTuples T (n+1)).card : ℝ) ≤
      (n+1) * (T.card : ℝ)^n * (3329 : ℝ)^(n+1) * B := by
  let f : T → (Fin k → ZMod 3329) := fun z ↦ reduce 3329 z.val.2
  let g : Fin (n+1) → (Fin n → T) → (Fin (n+1) → ZMod 3329) →
      (Fin k → ZMod 3329) :=
    fun j rest c ↦ ∑ i : Fin n, c (j.succAbove i) • f (rest i)
  let S : Finset (Fin (n+1) → T) :=
    (rawRankDeficientTuples T (n+1)).image (fun e : orderedTuples T (n+1) ↦ (e : Fin (n+1) → T))
  have hcard : S.card = (rawRankDeficientTuples T (n+1)).card := by
    change ((rawRankDeficientTuples T (n+1)).image
      (fun e : orderedTuples T (n+1) ↦ (e : Fin (n+1) → T))).card = _
    apply card_image_of_injective
    intro a b he
    exact Function.Embedding.ext (congrFun he)
  have hS : ∀ z ∈ S, ∃ j c, f (z j) = g j (Fin.removeNth j z) c := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := mem_image.mp hz
    have hr := (mem_filter.mp he).2
    obtain ⟨j, c, hcoeff, hrel⟩ :=
      inputRows_rank_deficient_affine (fun i ↦ rawAffinePoint (e i).val) hr
    refine ⟨j, c, ?_⟩
    rw [sum_erase_eq_succAbove] at hrel
    exact hrel
  have hc := FiniteDependentTupleCount.cardinal_le n f g S B (by
    intro y
    apply le_of_eq_of_le _ (hB y)
    have he := subtype_input_fiber_card T y
    apply Nat.cast_inj.mpr
    calc
      _ = ((univ : Finset T).filter fun a ↦ reduce 3329 a.val.2 = y).card := by
        apply congrArg Finset.card
        ext a
        simp only [mem_filter, f]
      _ = _ := he) hS
  rw [hcard] at hc
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_pow, Nat.cast_ofNat] using hc

end SigabaNeo.Wall1.RawPrefixOccupancy
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.raw_rank_deficient_card_le
