import Definitions.Def_Foundations_Game
import Mathlib.Algebra.Polynomial.Roots
import CslibFrontier.Probability.PMF.Uniform

/-!
# Symbolic collision probabilities in the generic-group discrete-log lower bound
Boneh–Shoup v0.6, Theorem 16.3, pp. 693–695. In Game 2 the formal linear
polynomials and the final guess are independent of the secret exponent. Each
pair of distinct polynomials rules out at most one evaluation point. This file
counts these points over any finite field, prior to the real-oracle coupling.
-/

namespace Foundations.GenericLog
open Polynomial

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Evaluation points at which distinct formal labels become equal. -/
noncomputable def collisions (S : Finset (Polynomial F)) : Finset F := by
  classical exact Finset.univ.filter fun a => ¬ Set.InjOn (fun f : Polynomial F => f.eval a) S

theorem card_collisions (S : Finset (Polynomial F)) (hdeg : ∀ f ∈ S, f.natDegree ≤ 1) :
    (collisions S).card ≤ S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [collisions]
  | @insert f S hf ih =>
    let overlap (g : Polynomial F) := Finset.univ.filter fun a : F => f.eval a = g.eval a
    have sub : collisions (insert f S) ⊆ collisions S ∪ S.biUnion overlap := by
      intro a ha
      simp only [collisions, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      change ¬ (∀ x ∈ (insert f S : Finset _), ∀ y ∈ (insert f S : Finset _),
        x.eval a = y.eval a → x = y) at ha
      push Not at ha
      obtain ⟨x,hx,y,hy,he,hn⟩ := ha
      simp only [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact False.elim (hn rfl)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨y,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩⟩)
      · apply Finset.mem_union_left
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,fun hi => hn (hi hx hy he)⟩
    have hS : ∀ g ∈ S, g.natDegree ≤ 1 := fun g hg => hdeg g (Finset.mem_insert_of_mem hg)
    have hpair (g : Polynomial F) (hg : g ∈ S) : (overlap g).card ≤ 1 := by
      by_contra! h
      have he : f = g := Polynomial.eq_of_natDegree_lt_card_of_eval_eq' f g (overlap g)
        (fun _ h => (Finset.mem_filter.mp h).2)
        (lt_of_le_of_lt (max_le (hdeg _ (Finset.mem_insert_self ..)) (hS g hg)) h)
      exact hf (he ▸ hg)
    have hun : (S.biUnion overlap).card ≤ S.card := calc
      _ ≤ ∑ g ∈ S, (overlap g).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ S, 1 := Finset.sum_le_sum hpair
      _ = _ := by simp
    calc
      _ ≤ _ := Finset.card_le_card sub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ S.card.choose 2 + S.card := Nat.add_le_add (ih hS) hun
      _ = _ := by simp [Finset.card_insert_of_notMem hf, Nat.choose_succ_succ, Nat.add_comm]


/-- Game 2 of Theorem 16.3: the formal table and the guess are sampled independently
of the secret field point. Count a guessed exponent or any label collision as success. -/
noncomputable def symbolicGame (D : PMF (Finset (Polynomial F) × F)) : PMF Bool :=
  D.bind fun r => (Cslib.Probability.PMF.uniformOfFintype F).map fun a =>
    decide (a ∈ insert r.2 (collisions r.1))

end Foundations.GenericLog
