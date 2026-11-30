import Definitions.Def_Foundations_MerklePuzzleTwoObservations

/-! # Balanced parameters contradict a uniform quadratic query estimate

For L=|K|=n and any block-space size m at least 2 n³(n+1)², the full ideal
cipher experiment has a two-query success probability of at least 1/(2n).
Labels are injective and different from the marker. The bound holds for
arbitrarily large block spaces, including super-polynomial choices.
-/
namespace Foundations.MerklePuzzleBalancedCounterexample
open MerklePuzzleTwoObservations MerklePuzzleFullRecovery Cslib.Probability

def labels (n m : ℕ) (h : n<m) (i : Fin n) : Fin m := ⟨i.val+1,by have := i.isLt;omega⟩
theorem distinct (n m : ℕ) (h : n<m) : Function.Injective (labels n m h) := by
  intro a b e;apply Fin.ext;have := congrArg Fin.val e; simpa [labels] using this

noncomputable def probability (n m : ℕ) (hn : 0<n) (hl : n<m) : ℝ := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero m := ⟨by omega⟩
  exact ((experiment (PMF.pure ()) (0 : Fin m) (labels n m hl)
    (fun _ => observe (I:=Fin n) (0 : Fin n)) 2 (fun _ => readout 0)).toOuterMeasure {true}).toReal

theorem lower_bound (n m : ℕ) (hn : 0<n) (hl : n<m) (large : 2*n^3*(n+1)^2≤m) :
    1/(2*(n : ℝ)) ≤ probability n m hn hl := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero m := ⟨by omega⟩
  let P := experiment (PMF.pure ()) (0 : Fin m) (labels n m hl)
    (fun _ => observe (I:=Fin n) (0 : Fin n)) 2 (fun _ => readout 0)
  let v := P.toOuterMeasure {true}
  have l := full_lower (0 : Fin m) (labels n m hl) (distinct ..) (0 : Fin n)
  change 1/(Fintype.card (Fin n) : ENNReal)≤v+_ at l
  simp only [Fintype.card_fin,error] at l
  have vf : v≠⊤ := by
    have h : v≤1 := (P.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      ((P.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _))
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h
  have mf : (m : ENNReal)≠0 := by exact_mod_cast (show m≠0 by omega)
  have fin : (n : ENNReal)^2*(n+1 : ENNReal)^2/m≠⊤ := by finiteness
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨vf,fin⟩) l
  simp [ENNReal.toReal_add vf fin,ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_add] at r
  change 1/(2*(n : ℝ)) ≤ v.toReal
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  have mr : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have size : 2*(n : ℝ)^3*(n+1)^2≤m := by exact_mod_cast large
  have err : (n : ℝ)^2*(n+1)^2/m ≤ 1/(2*n) := by
    rw [div_le_div_iff₀ mr (by positivity)]
    linarith only [size]
  have half : 1/(n:ℝ)=1/(2*n)+1/(2*n) := by field_simp;ring
  rw [←one_div (n:ℝ)] at r
  linarith

theorem violation (C n m : ℕ) (hn : 0<n) (hl : n<m) (large : 2*n^3*(n+1)^2≤m)
    (scale : 4*C<n) : (C : ℝ)*2/(n*n) < probability n m hn hl := by
  apply lt_of_lt_of_le _ (lower_bound n m hn hl large)
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  have hc : 4*(C : ℝ)<n := by exact_mod_cast scale
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right hc nr]

theorem arbitrary (C minBlocks : ℕ) : ∃ n m, ∃ hn : 0<n, ∃ hl : n<m,
    minBlocks≤m ∧ (C : ℝ)*2/(n*n) < probability n m hn hl := by
  let n := 4*C+1
  let m := minBlocks+2*n^3*(n+1)^2+n+1
  have hn : 0<n := by dsimp [n]; omega
  have hl : n<m := by dsimp [m]; omega
  refine ⟨n,m,hn,hl,?_,violation C n m hn hl ?_ ?_⟩
  · dsimp [m]; omega
  · dsimp [m]; omega
  · dsimp [n]; omega

end Foundations.MerklePuzzleBalancedCounterexample
