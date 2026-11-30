import Definitions.Def_Foundations_PrefixCBCExpansion
import Definitions.Def_Foundations_CommonSuffixTest

/-! # A prefix-free test schedule for CBC hash collisions (Corollary 7.5)
An unused final block, common to the entire schedule, preserves every collision
and makes the messages prefix-free. The original message may be empty. -/
namespace Foundations.CBCFreshSchedule
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion
abbrev Input (n L : ℕ) := Σ t : Fin (L+1), Fin t.val → Block n

def blocks {n L : ℕ} (x : Input n L) := List.ofFn x.2

def extend {n L : ℕ} (s : Block n) (x : Input n L) : CBCInput n (L+1) :=
  ⟨x.1,Fin.lastCases s x.2⟩

theorem blocks_extend {n L : ℕ} (s : Block n) (x : Input n L) :
    cbcInputBlocks (extend s x) = blocks x ++ [s] := by
  change List.ofFn (Fin.lastCases s x.2) = List.ofFn x.2 ++ [s]
  rw [List.ofFn_succ_last]; simp

theorem inj {n L : ℕ} : Function.Injective (blocks (n:=n) (L:=L)) := by
  rintro ⟨i,f⟩ ⟨j,g⟩ h
  have eq : i=j := Fin.ext (by simpa [blocks] using congrArg List.length h)
  subst j
  exact congrArg (Sigma.mk i) (List.ofFn_injective h)

def used {n L Q : ℕ} (m : Fin Q → Input n L) : Finset (Block n) :=
  Finset.univ.biUnion fun i => (blocks (m i)).toFinset

theorem exists_fresh {n L Q : ℕ} (m : Fin Q → Input n L) (space : L*Q < 2^n) :
    ∃ s : Block n, ∀ i, s ∉ blocks (m i) := by
  have bound : (used m).card ≤ Q*L := calc
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin Q,L := Finset.sum_le_sum fun i _ => (List.toFinset_card_le _).trans
      (by simpa [blocks] using Nat.le_of_lt_succ (m i).1.isLt)
    _ = _ := by simp
  have sm : (used m).card < (Finset.univ : Finset (Block n)).card := by
    simp only [Finset.card_univ,BitString.card]
    exact bound.trans_lt (Nat.mul_comm Q L ▸ space)
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_notMem_of_card_lt_card sm
  exact ⟨s,fun i h => hs (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr h⟩)⟩

noncomputable def suffix {n L Q : ℕ} (m : Fin Q → Input n L) :=
  ((Finset.univ \ used m).toList).headD (0 : Block n)

theorem fresh {n L Q : ℕ} (m : Fin Q → Input n L) (space : L*Q < 2^n) :
    ∀ i, suffix m ∉ blocks (m i) := by
  obtain ⟨v,hv⟩ := exists_fresh m space
  have hv' : v ∈ Finset.univ \ used m := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simpa [used] using hv⟩
  have hs : suffix m ∈ Finset.univ \ used m := by
    rw [← Finset.mem_toList]
    unfold suffix
    cases eq : (Finset.univ \ used m).toList with
    | nil => have hh := Finset.toList_eq_nil.mp eq; rw [hh] at hv'; exact False.elim (Finset.notMem_empty v hv')
    | cons => simp
  simpa [used] using (Finset.mem_sdiff.mp hs).2

theorem prefix_free {n L Q : ℕ} (m : Fin Q ↪ Input n L) (space : L*Q < 2^n) :
    CBCPrefixFree (List.ofFn (extend (suffix m) ∘ m)) := by
  rintro x hx y hy ne pref
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
  simp only [Function.comp_apply,blocks_extend] at pref
  have hl := pref.length_le
  simp only [List.length_append,List.length_singleton] at hl
  by_cases eq : (blocks (m i)).length = (blocks (m j)).length
  · have he := List.append_cancel_right (pref.eq_of_length (by simp [eq]))
    exact ne (congrArg (extend (suffix m)) (inj he))
  · have lt : (blocks (m i)).length < (blocks (m j)).length := by omega
    have he := pref.getElem (i := (blocks (m i)).length) (by simp)
    simp only [List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero,
      List.getElem_append_left lt] at he
    exact fresh m space j (he ▸ List.getElem_mem lt)

end Foundations.CBCFreshSchedule
