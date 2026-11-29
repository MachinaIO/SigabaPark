import Definitions.Def_LatticeAttack_Research_Wall1_CompatibleExtensionCard
import Definitions.Def_LatticeAttack_Research_Wall1_RawCompatibleChernoff

set_option autoImplicit true

/-! Dimension-sensitive counting of centered integer extensions of a fixed retained tuple. -/
set_option maxRecDepth 4096
noncomputable section
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset ControlledPlane AffineGraphMoments QaryMembership Matrix Submodule
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- The field representation of an added integer candidate, including its constant coordinate. -/
def rawExtensionPair {k : ℕ} (z : Candidate k) :=
  (augmented (rawAffinePoint z).2, (rawAffinePoint z).1)

/-- The augmented input/output representation preserves centered integer candidates. -/
theorem rawExtensionPair_injective_on {k : ℕ} (s t : Candidate k)
    (hs : ∀ i, -1664 ≤ rawFullVector s i ∧ rawFullVector s i ≤ 1664)
    (ht : ∀ i, -1664 ≤ rawFullVector t i ∧ rawFullVector t i ≤ 1664)
    (he : rawExtensionPair s = rawExtensionPair t) : s = t := by
  apply (Fin.appendEquiv (α := ℤ) 400 k).injective
  apply centered_reduce_injective _ _ hs ht
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · have h := congrFun (congrArg Prod.snd he) j
    simpa [rawExtensionPair, rawAffinePoint, reduce, rawFullVector] using h
  · have h := congrFun (congrArg Prod.fst he) j.succ
    simpa [rawExtensionPair, rawAffinePoint, augmented, reduce, rawFullVector] using h

/-- Centered candidates which can extend a fixed retained system without increasing its rank. -/
def rawExtensionSet {k h : ℕ} (T : Finset (Candidate k)) (z : Fin h → Candidate k) :=
  T.filter fun t ↦ ∃ p : CompatibleExtensionCard.Extension
    (inputRows (fun j ↦ rawAffinePoint (z j)))
    (outputRows (fun j ↦ rawAffinePoint (z j))) 0,
    p.1 = rawExtensionPair t

/-- A fixed nonempty retained tuple permits at most q^(rank-1) centered extensions. -/
theorem rawExtensionSet_card_le {k h : ℕ} (T : Finset (Candidate k))
    (hT : ∀ t ∈ T, ∀ i, -1664 ≤ rawFullVector t i ∧ rawFullVector t i ≤ 1664)
    (z : Fin h → Candidate k) (j : Fin h) :
    (rawExtensionSet T z).card ≤
      3329 ^ ((inputRows (fun l ↦ rawAffinePoint (z l))).rank - 1) := by
  let A := inputRows (fun l ↦ rawAffinePoint (z l))
  let B := outputRows (fun l ↦ rawAffinePoint (z l))
  have hex (t : rawExtensionSet T z) :
      ∃ p : CompatibleExtensionCard.Extension A B 0, p.1 = rawExtensionPair t.val :=
    (mem_filter.mp t.property).2
  choose code hc using hex
  have hinj : Function.Injective code := by
    intro s t he
    apply Subtype.ext
    apply rawExtensionPair_injective_on s.val t.val
      (hT _ (mem_filter.mp s.property).1) (hT _ (mem_filter.mp t.property).1)
    exact (hc s).symm.trans ((congrArg Subtype.val he).trans (hc t))
  let : Finite (CompatibleExtensionCard.Extension A B 0) := by
    unfold CompatibleExtensionCard.Extension
    infer_instance
  have hcard := Nat.card_le_card_of_injective code hinj
  let a : span (ZMod 3329) (Set.range A.row) := ⟨A.row j, subset_span ⟨j, rfl⟩⟩
  have ha : a.1 0 = 1 := rfl
  have hb := CompatibleExtensionCard.card_extension_le A B 0 a ha
  have hh := hcard.trans hb
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, ZMod.card,
    ← Matrix.rank_eq_finrank_span_row] using hh

/-- A dependent compatible integer tuple admits a deletion in the counted extension set. -/
theorem exists_raw_counted_deletion {k h : ℕ} (T : Finset (Candidate k))
    (z : Fin (h+1) → Candidate k) (hz : ∀ j, z j ∈ T)
    (hr : (inputRows (fun j ↦ rawAffinePoint (z j))).rank < h+1)
    (hc : ∀ l, outputRows (fun j ↦ rawAffinePoint (z j)) l ∈
      LinearMap.range (inputRows (fun j ↦ rawAffinePoint (z j))).mulVecLin) :
    ∃ j : Fin (h+1),
      (inputRows (fun l ↦ rawAffinePoint (z (j.succAbove l)))).rank =
        (inputRows (fun l ↦ rawAffinePoint (z l))).rank ∧
      z j ∈ rawExtensionSet T (fun l ↦ z (j.succAbove l)) := by
  obtain ⟨j, hrj, p, hp⟩ := CompatibleExtensionCard.exists_counted_deletion
    (inputRows (fun j ↦ rawAffinePoint (z j)))
    (outputRows (fun j ↦ rawAffinePoint (z j))) 0 (fun _ ↦ rfl) hr hc
  refine ⟨j, hrj, mem_filter.mpr ⟨hz j, ?_⟩⟩
  exact ⟨p, hp⟩

end SigabaNeo.Wall1.RawPrefixOccupancy
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.rawExtensionSet_card_le
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.exists_raw_counted_deletion
