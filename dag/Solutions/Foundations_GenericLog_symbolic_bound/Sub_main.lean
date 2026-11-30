import Definitions.Def_Foundations_GenericLog

open Foundations SigabaNeo

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] (T : ℕ) (D : PMF (Finset (Polynomial F) × F))
    (h : ∀ r ∈ D.support, r.1.card ≤ 3*T+2 ∧ ∀ f ∈ r.1, f.natDegree ≤ 1) :
    GenericLog.symbolicGame D true ≤ (((3*T+2).choose 2 + 1 : ℕ) : ENNReal) / Fintype.card F := by
  classical
  let bound : ENNReal := (((3*T+2).choose 2 + 1 : ℕ) : ENNReal) / Fintype.card F
  unfold GenericLog.symbolicGame
  rw [PMF.bind_apply]
  calc
    _ ≤ ∑' r, D r * bound := by
      apply tsum_le_tsum
      intro r
      by_cases hr : r ∈ D.support
      · apply mul_le_mul_right
        have hpt := (PMF.toOuterMeasure_apply_singleton
          ((Cslib.Probability.PMF.uniformOfFintype F).map fun a => decide (a ∈ insert r.2 (GenericLog.collisions r.1))) true).symm
        rw [hpt, PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
        have hfilter : (Finset.univ.filter fun a : F =>
            a ∈ (fun a => decide (a ∈ insert r.2 (GenericLog.collisions r.1))) ⁻¹' ({true} : Set Bool)) =
            insert r.2 (GenericLog.collisions r.1) := by ext; simp
        rw [hfilter]
        apply ENNReal.div_le_div_right
        exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((GenericLog.card_collisions r.1 (h r hr).2).trans (Nat.choose_le_choose 2 (h r hr).1)) 1)
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hr]
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
