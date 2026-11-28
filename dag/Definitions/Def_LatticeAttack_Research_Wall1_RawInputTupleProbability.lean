import Definitions.Def_LatticeAttack_Research_Wall1_RawInputTupleWitness
import Definitions.Def_LatticeAttack_Research_Wall1_RawFactorialRankSum
import Definitions.Def_LatticeAttack_Research_Wall1_TripleGroupedRankError

set_option autoImplicit true

/-! Joint input-hit probabilities as exact candidate rank sums. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset ControlledPlane TerminalProjection OrderedFiberTuples
open AffineGraphMoments QaryMembership DualExit
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

theorem raw_tuple_joint_average {k h : ℕ} (hk : k ≤ 512)
    (z : Fin h → Candidate k) :
    average (fun p : Sample × Column ↦
      if ∀ i, rawSyndrome hk p.1 (z i) = p.2 then (1 : ℝ) else 0) =
      rankWeight (fun i ↦ rawAffinePoint (z i)) := by
  let f (B : Design 400 (k+1) 3329) : ℝ :=
    if ∀ i, incident B (rawAffinePoint (z i)) then 1 else 0
  have hp := average_offsetDesign (m := 400) (n := 512) (q := 3329)
    (fun B ↦ f (designPrefix (show k+1 ≤ 513 by omega) B))
  simp only [prefix_offsetDesign hk, f, incident_rawAffinePoint_iff] at hp
  have ha : average (fun p : Sample × Column ↦
      if ∀ i, rawSyndrome hk p.1 (z i) = p.2 then (1 : ℝ) else 0) = average f := by
    simpa only [average, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type] using
      hp.trans (prefix_average (show k+1 ≤ 513 by omega) f)
  rw [ha]
  have hj := joint_probability (fun i ↦ rawAffinePoint (z i))
  simp only [probability, designs] at hj
  convert hj using 1
  simp only [average, f, sum_boole]
  congr 1
  apply congrArg (fun t : ℕ ↦ (t : ℝ))
  apply congrArg Finset.card
  ext B
  simp only [mem_filter, mem_univ, true_and]

theorem input_hits_probability_eq_rank_sum {k h : ℕ} (hk : k ≤ 512)
    (T : Finset (Candidate k))
    (hout : ∀ z ∈ T, ∀ j, -1664 ≤ z.1 j ∧ z.1 j ≤ 1664)
    (s : Fin h → Fin k → ℤ) (hs : Function.Injective s) :
    average (fun p : Sample × Column ↦
      if ∀ i, inputHit hk T p.1 p.2 (s i) then (1 : ℝ) else 0) =
      ∑ e ∈ (univ : Finset (orderedTuples T h)).filter
        (fun e ↦ (fun i ↦ (e i).val.2) = s),
        rankWeight (fun i ↦ rawAffinePoint (e i).val) := by
  simp_rw [input_hits_indicator_eq_tuple_sum hk T hout s hs]
  unfold average
  rw [sum_comm, sum_div]
  rw [sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases he : (fun i ↦ (e i).val.2) = s
  · have hin : ∀ i, (e i).val.2 = s i := congrFun he
    simp only [hin, true_and, ↓reduceIte]
    exact raw_tuple_joint_average hk (fun i ↦ (e i).val)
  · have hn : ¬ ∀ i, (e i).val.2 = s i := fun h ↦ he (funext h)
    simp only [he, ↓reduceIte]
    have hz (p : Sample × Column) :
        ¬ ∀ i, (e i).val.2 = s i ∧ rawSyndrome hk p.1 (e i).val = p.2 :=
      fun h ↦ hn (fun i ↦ (h i).1)
    simp only [hz, ↓reduceIte, sum_const_zero, zero_div]

/-- The joint-probability part of the grouped error is now identified with the actual law. -/
theorem groupedTripleRankError_eq_probability_sub_count {k : ℕ} (hk : k ≤ 512)
    (T : Finset (Candidate k))
    (hout : ∀ z ∈ T, ∀ j, -1664 ≤ z.1 j ∧ z.1 j ≤ 1664)
    (s : Fin 3 → Fin k → ℤ) (hs : Function.Injective s) :
    groupedTripleRankError T s =
      average (fun p : Sample × Column ↦
        if ∀ i, inputHit hk T p.1 p.2 (s i) then (1 : ℝ) else 0) -
      (((distinctInputTriples T).filter (fun e ↦ (fun i ↦ (e i).val.2) = s)).card : ℝ) /
        (3329 : ℝ)^1200 := by
  rw [groupedTripleRankError_eq, input_hits_probability_eq_rank_sum hk T hout s hs]
  have he : (distinctInputTriples T).filter (fun e ↦ (fun i ↦ (e i).val.2) = s) =
      (univ : Finset (orderedTuples T 3)).filter
        (fun e ↦ (fun i ↦ (e i).val.2) = s) := by
    ext e
    simp only [distinctInputTriples, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h ↦ h.2
    · intro h
      exact ⟨h.symm ▸ hs, h⟩
  rw [he]

end SigabaNeo.Wall1.RawPrefixOccupancy
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.input_hits_probability_eq_rank_sum

#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.groupedTripleRankError_eq_probability_sub_count
