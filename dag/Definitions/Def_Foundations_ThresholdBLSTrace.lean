import Definitions.Def_Foundations_ThresholdBLSAccountable

/-! Accountable BLS rejects exactly the faulty contributors or returns a verifying signature with its signer set. -/
namespace Foundations.ThresholdBLSTrace
open Pairing ThresholdBLSLinear ThresholdBLSAccountable ThresholdBLSSpan
variable (P : Certified.Params) {I : Type} [Fintype I] [DecidableEq I]
open Classical in
noncomputable def assemble (pk : I → W) (J : Finset I) (h : F P) (ss : I → W) : Sum (Finset I) (Finset I × W) :=
  let faults := bad P id J pk h ss
  if faults.Nonempty then .inl faults else .inr (J,aggregate P J ss)

theorem correct (a : I → F P) (J : Finset I) (h : F P) (ss : I → W) :
    let faults := J.filter fun i => ss i≠sign P (a i) h
    let pk := fun i => P.val.g2 (a i).val
    assemble P pk J h ss = if faults.Nonempty then .inl faults else .inr (J,sign P (∑ i∈J,a i) h) := by
  classical
  intro faults pk
  have eqn : bad P id J pk h ss=faults := by
    ext i
    simp [faults,pk,blame_law]
  unfold assemble
  rw [eqn]
  dsimp only
  split
  · rfl
  next no =>
    have all (i : I) (hi : i∈J) : ss i=sign P (a i) h := by
      by_contra e
      exact no ⟨i, Finset.mem_filter.mpr ⟨hi,e⟩⟩
    have same : aggregate P J ss=aggregate P J (fun i => sign P (a i) h) := by
      unfold aggregate target
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [all i (by simpa using hi)]
    rw [same,honest]

theorem verifies (a : I → F P) (J : Finset I) (h : F P) (ss : I → W) (z : Finset I × W)
    (hz : assemble P (fun i => P.val.g2 (a i).val) J h ss=.inr z) :
    trace z=J ∧ accepts P (fun i => BLSAggregateROM.key P (scalar P (a i))) h J.card z.1 z.2 := by
  rw [correct] at hz
  split at hz
  · cases hz
  · cases hz
    exact ⟨rfl,(checked ..).2 ⟨rfl,rfl⟩⟩

end Foundations.ThresholdBLSTrace
