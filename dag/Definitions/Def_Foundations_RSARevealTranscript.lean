import Definitions.Def_Foundations_RSARevealSimulation
import Mathlib.Data.Fintype.BigOperators

/-! # Counting independent marks on a complete adaptive RSA transcript

The full mask marks the output index, leaves every distinct revealed index
unmarked, and imposes no restriction elsewhere. The exact conditional
probability is independent of the total number of challenge images. -/
namespace Foundations.RSARevealMask
open scoped BigOperators
variable {I : Type} [DecidableEq I] [Fintype I]

def masks (Q : ℕ) (j : I) (s : Finset I) := Fintype.piFinset (fun i =>
  if i = j then ({0} : Finset (Fin (Q+1)))
  else if i ∈ s then Finset.univ.erase 0 else Finset.univ)

theorem mask_iff (Q : ℕ) (j : I) (s : Finset I) (hj : j ∉ s) (u : I → Fin (Q+1)) :
    u ∈ masks Q j s ↔ u j = 0 ∧ ∀ i ∈ s, u i ≠ 0 := by
  rw [masks,Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨by simpa using h j,?_⟩
    intro i hi
    have hn : i ≠ j := fun e => hj (e ▸ hi)
    simpa [hi,hn] using h i
  · rintro ⟨hu,hs⟩ i
    by_cases hi : i = j <;> by_cases hm : i ∈ s <;> simp_all

theorem card_masks (Q : ℕ) (j : I) (s : Finset I) (hj : j ∉ s) :
    (masks Q j s).card = Q^s.card * (Q+1)^(Fintype.card I - (s.card + 1)) := by
  classical
  rw [masks,Fintype.card_piFinset]
  let c := Finset.univ \ insert j s
  have hc : c.card = Fintype.card I - (s.card+1) := by simp [c,Finset.card_sdiff_of_subset,hj]
  rw [← hc]
  have he : (Finset.univ : Finset I) = insert j s ∪ c := by ext i; simp [c]
  rw [he,Finset.prod_union (Finset.disjoint_left.mpr (fun i hi h => (Finset.mem_sdiff.mp h).2 hi)),Finset.prod_insert hj]
  simp only [ite_true,Finset.card_singleton,one_mul]
  congr 1
  · calc _ = ∏ _i ∈ s, Q := by
               apply Finset.prod_congr rfl
               intro i hi
               have h : i ≠ j := fun e => hj (e ▸ hi)
               simp [hi,h,Finset.card_erase_of_mem]
           _ = _ := by simp
  · calc _ = ∏ _i ∈ c, (Q+1) := by
               apply Finset.prod_congr rfl
               intro i hi
               have h : i ≠ j ∧ i ∉ s := by simpa [c] using hi
               simp [h.1,h.2]
           _ = _ := by simp

theorem transcript_probability (Q : ℕ) (j : I) (s : Finset I) (hj : j ∉ s) (hs : s.card ≤ Q) :
    1 ≤ (2.72 : ℝ) * (Q+1) * ((masks Q j s).card / (Fintype.card (I → Fin (Q+1)) : ℝ)) := by
  have hsize : s.card + 1 ≤ Fintype.card I := by
    simpa [Finset.card_insert_of_notMem hj] using (insert j s).card_le_univ
  rw [card_masks _ _ _ hj]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  let n := Fintype.card I - (s.card+1)
  have he : Fintype.card I = s.card+1+n := by unfold n; omega
  have hp : ((Q:ℝ)+1)^Fintype.card I = (((Q:ℝ)+1)*((Q:ℝ)+1)^s.card)*((Q:ℝ)+1)^n := by
    conv_lhs => rw [he,pow_add,pow_succ]
    ring
  rw [hp]
  convert probability Q s.card hs using 2
  change _ * ((Q:ℝ)+1)^n / _ = _
  exact mul_div_mul_right _ _ (show ((Q:ℝ)+1)^n ≠ 0 by positivity)
end Foundations.RSARevealMask
