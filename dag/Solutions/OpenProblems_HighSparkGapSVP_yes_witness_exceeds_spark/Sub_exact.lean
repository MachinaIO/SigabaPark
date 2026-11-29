import Definitions.Def_Open_HighSparkGapSVP

open OpenProblems.HighSparkGapSVP

theorem solution
    {q N m k : ℕ}
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (w : Fin N → ℤ)
    (hSpark : hasSparkGt H k)
    (hkq : k < q)
    (hw : isNonzeroVec w)
    (hDual : inDualLattice H w) :
    k < l1Norm w := by
  by_cases hmod : ∃ i : Fin N, (w i : ZMod q) ≠ 0
  · have hspark_lt : k < hammingWeightModQ (fun i => (w i : ZMod q)) :=
      hSpark (fun i => (w i : ZMod q)) hmod hDual
    have hcard_le : hammingWeightModQ (fun i => (w i : ZMod q)) ≤ l1Norm w := by
      unfold hammingWeightModQ l1Norm
      calc
        (Finset.univ.filter (fun i : Fin N => (w i : ZMod q) ≠ 0)).card
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin N => (w i : ZMod q) ≠ 0), (1 : ℕ) := by
                simp
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => (w i : ZMod q) ≠ 0), (w i).natAbs := by
                apply Finset.sum_le_sum
                intro i hi
                have hne_mod : (w i : ZMod q) ≠ 0 := (Finset.mem_filter.mp hi).2
                have hne_int : w i ≠ 0 := by
                  intro hzero
                  apply hne_mod
                  simp [hzero]
                exact Int.natAbs_pos.mpr hne_int
        _ ≤ ∑ i : Fin N, (w i).natAbs := by
                apply Finset.sum_le_sum_of_subset
                exact Finset.filter_subset _ _
    exact Nat.lt_of_lt_of_le hspark_lt hcard_le
  · push_neg at hmod
    obtain ⟨i₀, hi₀⟩ := hw
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (w i₀) q).mp (hmod i₀)
    have hdvd_nat : q ∣ (w i₀).natAbs := ⟨c.natAbs, by rw [hc, Int.natAbs_mul, Int.natAbs_natCast]⟩
    have hpos : 0 < (w i₀).natAbs := Int.natAbs_pos.mpr hi₀
    have hq_le_entry : q ≤ (w i₀).natAbs := Nat.le_of_dvd hpos hdvd_nat
    have hentry_le_norm : (w i₀).natAbs ≤ l1Norm w := by
      unfold l1Norm
      exact Finset.single_le_sum (f := fun i : Fin N => (w i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    exact Nat.lt_of_lt_of_le hkq (le_trans hq_le_entry hentry_le_norm)
