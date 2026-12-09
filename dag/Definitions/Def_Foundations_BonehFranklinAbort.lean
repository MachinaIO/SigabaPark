import Definitions.Def_Foundations_BonehFranklinAdaptive
import Definitions.Def_Foundations_BLSMarking

/-! # Equalized non-abort probability for Boneh–Franklin transcripts

A challenge fixes one of the two legal target identities. The selected
target must be marked and every extracted identity must be unmarked.
Testing extra independent dummy marks equalizes the success probability
across all legal transcripts, including repeated extraction queries.
-/
namespace Foundations.BonehFranklin.Abort
open Cslib
variable {I : Type} [Fintype I] [DecidableEq I]

def checked (S : Finset I) (Q : ℕ) : Finset (I ⊕ Fin Q) :=
  S.map Function.Embedding.inl ∪
    (Finset.univ.filter (fun i : Fin Q => i.val < Q-S.card)).map Function.Embedding.inr

theorem count (S : Finset I) (Q : ℕ) (h : S.card≤Q) : (checked S Q).card=Q := by
  have hd : Disjoint (S.map (Function.Embedding.inl : I ↪ I ⊕ Fin Q))
      ((Finset.univ.filter (fun i : Fin Q => i.val < Q-S.card)).map Function.Embedding.inr) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hj
    cases hb
  rw [checked,Finset.card_union_of_disjoint hd,Finset.card_map,Finset.card_map]
  have eq : (Finset.univ.filter (fun i : Fin Q => i.val < Q-S.card)).card=Q-S.card := by
    let e : Fin (Q-S.card) ↪ Fin Q := ⟨fun i => ⟨i.val,i.isLt.trans_le (Nat.sub_le ..)⟩,
      fun _ _ h => Fin.ext (congrArg (fun j : Fin Q => j.val) h)⟩
    have ex : Finset.univ.filter (fun i : Fin Q => i.val<Q-S.card)=Finset.univ.map e := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
      exact ⟨fun hi => ⟨⟨i.val,hi⟩,rfl⟩,fun ⟨j,hj⟩ => hj ▸ j.isLt⟩
    rw [ex,Finset.card_map,Finset.card_fin]
  omega

theorem mass (μ : PMF Bool) (Q : ℕ) (S : Finset I) (target : I)
    (fresh : target ∉ S) (cap : S.card≤Q) :
    (Probability.PMF.pi (fun _ : I ⊕ Fin Q => μ)).toOuterMeasure
      {f | ∀ i, f i ∈ BLSMarking.allowable (checked S Q) (.inl target) i} =
      μ true * (μ false)^Q := by
  have ht : Sum.inl target ∉ checked S Q := by
    intro hm
    rcases Finset.mem_union.mp hm with left|right
    · obtain ⟨a,ha,he⟩ := Finset.mem_map.mp left
      exact fresh ((Sum.inl.inj he) ▸ ha)
    · obtain ⟨_,_,he⟩ := Finset.mem_map.mp right
      cases he
  rw [BLSMarking.mark_mass μ _ _ ht,count S Q cap]

end Foundations.BonehFranklin.Abort
