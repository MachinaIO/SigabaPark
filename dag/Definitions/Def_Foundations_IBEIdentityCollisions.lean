import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
/-! # Choosing an IBE identity after seeing random-oracle replies
Boneh–Shoup §15.6.2, discussion of (15.28). A uniform function on ten
distinct inputs models ten independent replies; one selected extraction
identity and a different challenge identity can share a reply. -/
namespace Foundations.IBEIdentityCollisions
abbrev Table (t n : ℕ) := Fin t → Fin n
def pairs (t : ℕ) := (List.finRange t).flatMap fun i => (List.finRange t).map fun j => (i,j)
def select {t n : ℕ} (h : Table t n) :=
  (pairs t).find? fun (i,j) => decide (i ≠ j ∧ h i = h j)
theorem found {t n : ℕ} (h : Table t n) :
    (select h).isSome = true ↔ ¬ Function.Injective h := by
  simp only [select,List.isSome_find?,List.any_eq_true,pairs,List.mem_flatMap,List.mem_map,List.mem_finRange,
    true_and,Prod.exists,decide_eq_true_eq]
  constructor
  · rintro ⟨x,y,_,hne,he⟩ hi
    exact hne (hi he)
  · intro hn
    obtain ⟨x,y,he,hne⟩ := Function.not_injective_iff.mp hn
    exact ⟨x,y,⟨x,y,rfl⟩,hne,he⟩
theorem distinct_same {t n : ℕ} (h : Table t n) (i j : Fin t) (hs : select h=some (i,j)) :
    i≠j ∧ h i=h j := by
  simpa using List.find?_some hs
noncomputable def count (t n : ℕ) := Fintype.card {h : Table t n // ¬ Function.Injective h}
theorem count_eq (t n : ℕ) : count t n = n^t-n.descFactorial t := by
  classical
  let e : {h : Table t n // Function.Injective h} ≃ (Fin t ↪ Fin n) :=
    ⟨fun h => ⟨h.val,h.property⟩,fun f => ⟨f,f.injective⟩,fun _ => rfl,fun _ => rfl⟩
  unfold count
  rw [Fintype.card_subtype_compl,Fintype.card_congr e]
  simp
noncomputable def probability (t n : ℕ) : ℚ := (count t n : ℚ)/(n:ℚ)^t
theorem ten : (11:ℚ)/256 < probability 10 256/2 := by
  rw [probability,count_eq]
  norm_num [Nat.descFactorial_succ,Nat.descFactorial_zero]
end Foundations.IBEIdentityCollisions
