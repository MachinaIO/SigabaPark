import Definitions.Def_Open_HighSparkGapSVP

namespace OpenProblems.HighSparkCyclicMatrix

open OpenProblems.HighSparkGapSVP

private instance prime769 : Fact (Nat.Prime 769) := ⟨by norm_num⟩

private theorem primitive : IsPrimitiveRoot (5 : ZMod 769) 128 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  exact orderOf_eq_prime_pow (p := 2) (n := 6) (by decide) (by decide)

private def node (i : Fin 128) : ZMod 769 := 5 ^ i.val

/-- The nonconstant powers of 128 distinct roots of unity over the field of order 769. -/
def cyclicMatrix : Matrix (Fin 128) (Fin 64) (ZMod 769) :=
  fun i j => node i ^ (j.val + 1)

theorem column_sum (j : Fin 64) : ∑ i, cyclicMatrix i j = 0 := by
  let r : ZMod 769 := 5 ^ (j.val + 1)
  have hn : r ≠ 1 := by
    intro h
    have := (primitive.pow_eq_one_iff_dvd _).mp h
    have := Nat.le_of_dvd (by omega : 0 < j.val+1) this
    omega
  have hp : r ^ 128 = 1 := by
    dsimp [r]
    rw [← pow_mul, Nat.mul_comm, pow_mul, primitive.pow_eq_one, one_pow]
  calc
    ∑ i, cyclicMatrix i j = ∑ i : Fin 128, r ^ i.val := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [cyclicMatrix, node, r, ← pow_mul, Nat.mul_comm i.val]
    _ = ∑ i ∈ Finset.range 128, r ^ i := Fin.sum_univ_eq_sum_range _ _
    _ = 0 := by rw [geom_sum_eq hn, hp]; simp

/-- Every modular relation has support greater than 64. -/
theorem spark64 : hasSparkGt cyclicMatrix 64 := by
  classical
  intro v hv hz
  by_contra! hsmall
  let s := Finset.univ.filter (fun i => v i ≠ 0)
  have hs : Fintype.card s ≤ 64 := by rw [Fintype.card_coe]; exact hsmall
  let e := (Fintype.equivFin s).symm
  let f : Fin (Fintype.card s) → ZMod 769 := fun t => node (e t).val
  let a : Fin (Fintype.card s) → ZMod 769 := fun t => v (e t).val * f t
  have hf : Function.Injective f := by
    intro t u h
    apply e.injective
    apply Subtype.ext
    apply Fin.ext
    exact primitive.pow_inj (e t).val.isLt (e u).val.isLt h
  have ha : a = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro k
    let j : Fin 64 := ⟨k.val, lt_of_lt_of_le k.isLt hs⟩
    let g := fun i => v i * cyclicMatrix i j
    calc
      ∑ t, a t * f t ^ k.val = ∑ t, g (e t).val := by
        apply Finset.sum_congr rfl
        intro t _
        dsimp [g, a, f, cyclicMatrix, j]
        rw [pow_succ]
        ring
      _ = ∑ t : s, g t.val := e.sum_comp (fun t : s => g t.val)
      _ = ∑ i ∈ s, g i := (Finset.sum_subtype s (fun _ => Iff.rfl) g).symm
      _ = ∑ i, g i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ h
        have : v i = 0 := by simpa [s] using h
        simp [g, this]
      _ = 0 := hz j
  obtain ⟨i, hi⟩ := hv
  let u : s := ⟨i, by simp [s, hi]⟩
  have hh := congrFun ha (e.symm u)
  have hnode : node i ≠ 0 := pow_ne_zero _ (by decide)
  simp [a, f, u, hi, hnode] at hh

theorem spark32 : hasSparkGt cyclicMatrix 32 := by
  intro v hv hz
  exact lt_trans (by decide : 32 < 64) (spark64 v hv hz)

theorem gapNoZero : isGapSVPNo cyclicMatrix 0 := by
  intro w hw _
  obtain ⟨i, hi⟩ := hw
  exact lt_of_lt_of_le (Int.natAbs_pos.mpr hi) (Finset.single_le_sum
    (fun j _ => Nat.zero_le (w j).natAbs) (Finset.mem_univ i))

/-- A nonzero integer dual vector has L1 norm strictly greater than 64. -/
theorem gapNo64 : isGapSVPNo cyclicMatrix 64 := by
  intro w hw hDual
  by_cases hmod : ∃ i : Fin 128, (w i : ZMod 769) ≠ 0
  · have hspark_lt : 64 < hammingWeightModQ (fun i => (w i : ZMod 769)) :=
      spark64 (fun i => (w i : ZMod 769)) hmod hDual
    have hcard_le : hammingWeightModQ (fun i => (w i : ZMod 769)) ≤ l1Norm w := by
      unfold hammingWeightModQ l1Norm
      calc
        (Finset.univ.filter (fun i : Fin 128 => (w i : ZMod 769) ≠ 0)).card
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin 128 => (w i : ZMod 769) ≠ 0), (1 : ℕ) := by
                simp
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 128 => (w i : ZMod 769) ≠ 0), (w i).natAbs := by
                apply Finset.sum_le_sum
                intro i hi
                have hne_mod : (w i : ZMod 769) ≠ 0 := (Finset.mem_filter.mp hi).2
                have hne_int : w i ≠ 0 := by
                  intro hzero
                  apply hne_mod
                  simp [hzero]
                exact Int.natAbs_pos.mpr hne_int
        _ ≤ ∑ i : Fin 128, (w i).natAbs := by
                apply Finset.sum_le_sum_of_subset
                exact Finset.filter_subset _ _
    exact Nat.lt_of_lt_of_le hspark_lt hcard_le
  · push Not at hmod
    obtain ⟨i₀, hi₀⟩ := hw
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (w i₀) 769).mp (hmod i₀)
    have hdvd_nat : 769 ∣ (w i₀).natAbs := ⟨c.natAbs, by rw [hc, Int.natAbs_mul, Int.natAbs_natCast]⟩
    have hpos : 0 < (w i₀).natAbs := Int.natAbs_pos.mpr hi₀
    have hq_le_entry : 769 ≤ (w i₀).natAbs := Nat.le_of_dvd hpos hdvd_nat
    have hentry_le_norm : (w i₀).natAbs ≤ l1Norm w := by
      unfold l1Norm
      exact Finset.single_le_sum (f := fun i : Fin 128 => (w i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    exact Nat.lt_of_lt_of_le (by decide : 64 < 769) (le_trans hq_le_entry hentry_le_norm)

end OpenProblems.HighSparkCyclicMatrix
