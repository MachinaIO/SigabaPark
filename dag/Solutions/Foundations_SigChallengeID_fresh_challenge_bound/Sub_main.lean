import Definitions.Def_Foundations_SigChallengeIDLaws

open Foundations SigabaNeo Cslib Foundations.SigChallengeID

theorem solution
    {H : Type} (hist : PMF H) (past : H → Finset Word) (vk commit : H → Word)
    (p : ID.Params) (n N Q : ℕ) (pw : Word) (G S V : Machine) (hv : V.Deterministic)
    (hQ : ∀ h ∈ hist.support, (past h).card ≤ Q) :
    let I := implementation p n N pw G S V hv
    (hist.bind (fun h => (ID.verify1 p I (vk h) (commit h)).map
      (fun r => decide (r.1 ∈ past h)))).toOuterMeasure {true} ≤
      Q * ((1 : ENNReal) / 2^n) := by
  intro I
  change (hist.bind _).toOuterMeasure _ ≤ _
  rw [PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' h, hist h * (Q * ((1 : ENNReal) / 2^n)) := by
      apply ENNReal.tsum_le_tsum
      intro h
      by_cases hh : h ∈ hist.support
      · apply mul_le_mul' le_rfl
        change ((ID.verify1 p (implementation p n N pw G S V hv) _ _).map _).toOuterMeasure _ ≤ _
        rw [uniform_challenge,PMF.map_comp,PMF.toOuterMeasure_map_apply]
        have eq : (fun c : Word => decide (c ∈ past h)) ⁻¹' ({true} : Set Bool) = (past h : Set Word) := by
          ext c; simp
        change (uniformWord n).toOuterMeasure ((fun c : Word => decide (c ∈ past h)) ⁻¹' {true}) ≤ _
        rw [eq]
        exact (BitString.toOuterMeasure_uniformList_finset_le n _).trans
          (mul_le_mul' (Nat.cast_le.mpr (hQ h hh)) le_rfl)
      · rw [(PMF.apply_eq_zero_iff ..).mpr hh,zero_mul,zero_mul]
    _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
