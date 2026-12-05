import Definitions.Def_Foundations_SealedTagHybrid
import Definitions.Def_Foundations_RejectionGuess

/-! Equation (9.15). Histories are stored newest first. A repeated IV is assigned
to the first corresponding encryption in chronological order, as in Game 2. -/
namespace Foundations.SealedTagSelection
open SigabaNeo SealedTagHybrid RejectionGuess
open scoped ENNReal
abbrev Trace := SealedTagHybrid.W × List Seen
noncomputable def trial (Q : ℕ) (j : Option ℕ) (verify : Seen → SealedTagHybrid.W → ℝ≥0∞) (z : Trace) : ℝ≥0∞ :=
  match decodeArgs 2 z.1 with
  | some [iv,u] =>
    let xs := z.2.reverse.take Q
    let i := xs.findIdx (fun r => r.iv == iv)
    if hi : i < xs.length then
      if (j = none ∨ j = some i) ∧ encodeTuple [iv,u] ∉ z.2.map (fun r => encodeTuple [r.iv,r.payload])
        then verify xs[i] u else 0
    else 0
  | _ => 0

theorem partition (Q : ℕ) (v : Seen → SealedTagHybrid.W → ℝ≥0∞) (z : Trace) :
    trial Q none v z = ∑ j ∈ Finset.range Q, trial Q (some j) v z := by
  unfold trial
  split
  next iv u he =>
    simp only [he]
    split
    next hi =>
      have hr : (z.2.reverse.take Q).findIdx (fun r => r.iv == iv) < Q :=
        lt_of_lt_of_le hi (by simp)
      by_cases fresh : encodeTuple [iv,u] ∉ z.2.map (fun r => encodeTuple [r.iv,r.payload])
      · simp [-List.findIdx_take,-List.mem_map,fresh,hi,hr]
      · simp [-List.mem_map,fresh,hi]
    next => simp
  next he =>
    symm
    apply Finset.sum_eq_zero
    intro j _
    rfl

theorem choose_slot (Q : ℕ) (hQ : 0 < Q) (μ : PMF Trace) (v : Seen → SealedTagHybrid.W → ℝ≥0∞) :
    ∃ j < Q, avg μ (trial Q none v) ≤ Q * avg μ (trial Q (some j) v) := by
  have hn : (Finset.range Q).Nonempty := ⟨0,Finset.mem_range.mpr hQ⟩
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image (Finset.range Q) (fun i => avg μ (trial Q (some i) v)) hn
  refine ⟨j,Finset.mem_range.mp hj,?_⟩
  calc
    _ = ∑ i ∈ Finset.range Q, avg μ (trial Q (some i) v) := by
      rw [← avg_sum]; exact congrArg (avg μ) (funext (partition Q v))
    _ ≤ ∑ _i ∈ Finset.range Q, avg μ (trial Q (some j) v) := Finset.sum_le_sum hm
    _ = _ := by simp

end Foundations.SealedTagSelection
