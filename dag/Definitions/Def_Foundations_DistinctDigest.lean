import Definitions.Def_Foundations_Game
import CslibFrontier.Probability.IID.Birthday

/-! Boneh–Shoup Lemma 8.2, p. 294. Count distinct messages with a common
digest in independent samples. The digest distribution may be arbitrarily
biased. For positive N the prescribed sample count is ⌈2√N⌉+1. -/
namespace Foundations.DistinctDigest
open Cslib.Probability.PMF
open scoped ENNReal

def samples (N : ℕ) := Nat.sqrt (4*N-1)+2

def collision {α β : Type} {k : ℕ} (H : α → β) (v : Fin k → α) : Prop :=
  ∃ i j, v i ≠ v j ∧ H (v i) = H (v j)

theorem complement_bound {α β : Type} {k : ℕ} (H : α → β) (μ : PMF (Fin k → α)) :
    prob μ (fun v => ¬ Function.Injective (H ∘ v)) ≤
      prob μ (collision H) + prob μ (fun v => ¬ Function.Injective v) := by
  let C := {v : Fin k → α | collision H v}
  let D := {v : Fin k → α | ¬ Function.Injective v}
  have sub : {v : Fin k → α | ¬ Function.Injective (H ∘ v)} ⊆ C ∪ D := by
    intro v hv
    by_cases hi : Function.Injective v
    · left
      change ¬ ∀ i j, (H ∘ v) i = (H ∘ v) j → i = j at hv
      push Not at hv
      obtain ⟨i,j,eq,ne⟩ := hv
      exact ⟨i,j,fun e => ne (hi e),eq⟩
    · exact Or.inr hi
  have fin (S : Set (Fin k → α)) : μ.toOuterMeasure S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((μ.toOuterMeasure.mono (Set.subset_univ S)).trans_eq
      ((μ.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)))
  have h : μ.toOuterMeasure {v : Fin k → α | ¬ Function.Injective (H ∘ v)} ≤ μ.toOuterMeasure C + μ.toOuterMeasure D := (μ.toOuterMeasure_mono (fun _ h => sub h.1)).trans (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) C D)
  simpa only [prob,C,D,ENNReal.toReal_add (fin _) (fin _)] using
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin C,fin D⟩) h)

theorem sizes (N : ℕ) (hN : 0 < N) :
    4*N ≤ samples N * (samples N-1) ∧ samples N * (samples N-1) ≤ 12*N ∧
      2*samples N ≤ 100*N+2 := by
  let a := Nat.sqrt (4*N-1)
  have h1 : a*a ≤ 4*N-1 := Nat.sqrt_le _
  have h2 : 4*N-1 < (a+1)*(a+1) := Nat.lt_succ_sqrt _
  have hz : 4*N-1+1 = 4*N := by omega
  have ha : a ≤ 2*N := by
    by_contra! hh
    have hh' : (2*N+1)*(2*N+1) ≤ a*a := Nat.mul_le_mul hh hh
    nlinarith
  change 4*N ≤ (a+2)*(a+2-1) ∧ (a+2)*(a+2-1) ≤ 12*N ∧ 2*(a+2) ≤ 100*N+2
  rw [show a+2-1 = a+1 by omega]
  constructor
  · exact (show 4*N ≤ (a+1)*(a+1) by omega).trans (Nat.mul_le_mul_right _ (by omega))
  · constructor <;> nlinarith

theorem probability {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (H : α → β) (hM : 100*Fintype.card β ≤ Fintype.card α) :
    (1/2 : ℝ) ≤ prob (iid (uniformOfFintype α) (samples (Fintype.card β))) (collision H) := by
  let n := Fintype.card β
  let m := Fintype.card α
  let k := samples n
  let μ := uniformOfFintype α
  have hn : 0 < n := Fintype.card_pos
  have hm : 0 < m := Fintype.card_pos
  obtain ⟨hk1,hk2,hk3⟩ := sizes n hn
  change 4*n ≤ k*(k-1) at hk1
  change k*(k-1) ≤ 12*n at hk2
  have hk : 1 ≤ k := by simp [k,samples]
  have lower : (4:ℝ)*n ≤ (k:ℝ)*(k-1) := by
    have h : ((4*n:ℕ):ℝ) ≤ ((k*(k-1):ℕ):ℝ) := by exact_mod_cast hk1
    simpa [Nat.cast_sub hk] using h
  have upper : (k:ℝ)*(k-1) ≤ 12*n := by
    have h : ((k*(k-1):ℕ):ℝ) ≤ ((12*n:ℕ):ℝ) := by exact_mod_cast hk2
    simpa [Nat.cast_sub hk] using h
  have hc : (0.63:ℝ) ≤ prob (iid μ k) (fun v => ¬ Function.Injective (H ∘ v)) := by
    have h := min_le_iid_not_injective (μ.map H) k
    have h1 : (1:ℝ) ≤ (k:ℝ)*(k-1)/(4*n) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [min_eq_right (by change (0.63:ℝ) ≤ (k:ℝ)*(k-1)/(4*n); linarith),Cslib.Probability.PMF.iid_map,PMF.toOuterMeasure_map_apply] at h
    exact h
  have hd : prob (iid μ k) (fun v => ¬ Function.Injective v) ≤ (0.12:ℝ) := by
    have h0 := iid_uniformOfFintype_not_injective_le_one_sub_exp_neg (α := α) (k := k)
      (show 2*k ≤ Fintype.card α+2 from hk3.trans (Nat.add_le_add_right hM 2))
    have h1 := Real.add_one_le_exp (-((k:ℝ)*(k-1)/m))
    have h2 : (k:ℝ)*(k-1)/m ≤ 0.12 := (div_le_iff₀ (by positivity)).mpr (by
      have h : (100:ℝ)*n ≤ m := by exact_mod_cast hM
      linarith)
    change prob (iid μ k) _ ≤ 1-Real.exp (-((k:ℝ)*(k-1)/m)) at h0
    linarith
  linarith [complement_bound H (iid μ k)]

end Foundations.DistinctDigest
