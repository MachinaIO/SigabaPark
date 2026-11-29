import Definitions.Def_LatticeAttack_Research_Wall1_RawExtensionCard

set_option autoImplicit true

/-! Counting tuple families by a retained tuple, a deletion position, and a compatible extension. -/
set_option maxRecDepth 4096
noncomputable section
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset ControlledPlane AffineGraphMoments OrderedFiberTuples
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- Delete one entry of an arbitrary ordered tuple. -/
def deleteRawTuple {k h : ℕ} {T : Finset (Candidate k)}
    (e : orderedTuples T (h+1)) (j : Fin (h+1)) : orderedTuples T h :=
  j.succAboveEmb.trans e

/-- Count a family covered by dimension-sensitive extensions of retained tuples. -/
theorem tuple_card_le_extensions {k h r : ℕ} (T : Finset (Candidate k))
    (hT : ∀ t ∈ T, ∀ i, -1664 ≤ rawFullVector t i ∧ rawFullVector t i ≤ 1664)
    (hh : 0 < h) (S : Finset (orderedTuples T (h+1))) (D : Finset (orderedTuples T h))
    (hD : ∀ d ∈ D, (inputRows (fun l ↦ rawAffinePoint (d l).val)).rank = r)
    (hS : ∀ e ∈ S, ∃ j : Fin (h+1), deleteRawTuple e j ∈ D ∧
      (e j).val ∈ rawExtensionSet T (fun l ↦ (deleteRawTuple e j l).val)) :
    S.card ≤ (h+1) * D.card * 3329^(r-1) := by
  have hex (e : S) := hS e.val e.property
  choose index hi using hex
  let code (e : S) : Fin (h+1) ×
      (Σ d : D, rawExtensionSet T (fun l ↦ (d.val l).val)) :=
    (index e, ⟨⟨deleteRawTuple e.val (index e), (hi e).1⟩,
      ⟨(e.val (index e)).val, (hi e).2⟩⟩)
  have hinj : Function.Injective code := by
    intro e f he
    have hj : index e = index f := congrArg Prod.fst he
    have hd : deleteRawTuple e.val (index e) = deleteRawTuple f.val (index f) :=
      congrArg (fun x ↦ x.2.1.val) he
    have hv : (e.val (index e)).val = (f.val (index f)).val :=
      congrArg (fun x ↦ x.2.2.val) he
    rw [hj] at hd hv
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    rcases Fin.eq_self_or_eq_succAbove (index f) i with rfl | ⟨l, rfl⟩
    · exact Subtype.ext hv
    · exact congrArg (fun d : orderedTuples T h ↦ d l) hd
  have hc := Fintype.card_le_of_injective code hinj
  have hb (d : D) : (rawExtensionSet T (fun l ↦ (d.val l).val)).card ≤ 3329^(r-1) := by
    have hb := rawExtensionSet_card_le T hT (fun l ↦ (d.val l).val) ⟨0, hh⟩
    rw [hD d.val d.property] at hb
    exact hb
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma,
    Fintype.card_coe] at hc
  calc
    S.card ≤ (h+1) * ∑ d : D, (rawExtensionSet T (fun l ↦ (d.val l).val)).card := hc
    _ ≤ (h+1) * ∑ _d : D, 3329^(r-1) := Nat.mul_le_mul_left _ (sum_le_sum (fun d _ ↦ hb d))
    _ = _ := by simp [mul_assoc]

end SigabaNeo.Wall1.RawPrefixOccupancy
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.tuple_card_le_extensions
