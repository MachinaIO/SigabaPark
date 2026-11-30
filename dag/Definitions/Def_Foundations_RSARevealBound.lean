import Definitions.Def_Foundations_RSARevealTranscript

/-! # Adaptive repeated-RSA advantage on the unit group

For any fixed challenge root, the simulator sees its power only. The change
of variables on the blinding table removes the dependence of the real
transcript on the independent marks. This gives the 2.72 (Q+1) bound on the
unit-group game, for every adaptive strategy with at most Q distinct reveals. -/
namespace Foundations.RSARevealMask
open RevealInversion
open scoped BigOperators
variable {I G : Type} [DecidableEq I] [Fintype I] [CommGroup G] [Fintype G] [DecidableEq G]

def flag (Q : ℕ) (u : I → Fin (Q+1)) (i : I) := decide (u i = 0)

noncomputable def success (Q e : ℕ) (A : Strategy I G G) (t : ℕ) (root : G)
    (u : I → Fin (Q+1)) (z : I → G) : ℝ :=
  if wins (·^e) (root^e) (invert e A t (root^e) z (flag Q u)) then 1 else 0

theorem unit_bound (Q e : ℕ) (A : Strategy I G G) (t : ℕ) (root : G)
    (hQ : ∀ (xs : I → G) i x l, run A (fun j => (xs j)^e) (fun j => some (xs j)) t [] =
      some ((i,x),l) → (l.map Prod.fst).toFinset.card ≤ Q) :
    (∑ xs : I → G, if (real (·^e) A t xs).isSome then (1 : ℝ) else 0) ≤
    (2.72 : ℝ)*(Q+1) * ((∑ u, ∑ z, success Q e A t root u z) /
      (Fintype.card (I → Fin (Q+1)) : ℝ)) := by
  classical
  let N := Fintype.card (I → Fin (Q+1))
  let F := fun (u : I → Fin (Q+1)) (xs : I → G) =>
    success Q e A t root u ((blind (flag Q u) root).symm xs)
  have hf (u) : (∑ xs, F u xs) = ∑ z, success Q e A t root u z :=
    (blind (flag Q u) root).symm.sum_comp (success Q e A t root u)
  have hn : (0:ℝ) < N := by dsimp [N]; positivity
  have pos (u xs) : 0 ≤ F u xs := by simp [F,success]; split_ifs <;> norm_num
  have localBound (xs : I → G) :
      (if (real (·^e) A t xs).isSome then (1:ℝ) else 0) ≤
      2.72*(Q+1)*((∑ u,F u xs)/(N:ℝ)) := by
    by_cases hwin : (real (·^e) A t xs).isSome
    · rw [if_pos hwin]
      unfold real at hwin
      cases hr : run A ((·^e) ∘ xs) (fun j => some (xs j)) t [] with
      | none => simp [hr] at hwin
      | some res =>
        obtain ⟨⟨j,x⟩,l⟩ := res
        have hi : j ∉ l.map Prod.fst ∧ x^e = (xs j)^e := by
          by_cases h : j ∈ l.map Prod.fst <;> simp_all
        let seen := (l.map Prod.fst).toFinset
        have hj : j ∉ seen := by simpa [seen] using hi.1
        have hmask := transcript_probability Q j seen hj (hQ xs j x l hr)
        apply hmask.trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_right _ hn.le
        have hsum : (∑ u ∈ masks Q j seen, F u xs) = (masks Q j seen).card := by
          calc _ = ∑ _u ∈ masks Q j seen, (1 : ℝ) := by
                     apply Finset.sum_congr rfl
                     intro u hu
                     obtain ⟨hmark,hs⟩ := (mask_iff Q j seen hj u).mp hu
                     let z := (blind (flag Q u) root).symm xs
                     have hreal : blind (flag Q u) root z = xs := Equiv.apply_symm_apply ..
                     have hcall := successful e A t root z (flag Q u) j x l (by simpa [hreal,Function.comp_def] using hr)
                       (fun a ha => by simp [flag,hs a (by simpa [seen] using ha)])
                       (by simp [flag,hmark]) (by simpa [hreal] using hi.2)
                     obtain ⟨v,hv,hp⟩ := hcall
                     change success Q e A t root u z = 1
                     simp [success,wins,hv,hp]
               _ = _ := by simp
        rw [← hsum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => pos i xs)
    · rw [if_neg hwin]
      exact mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg (fun i _ => pos i xs)) hn.le)
  calc _ ≤ ∑ xs : I → G, 2.72*(Q+1)*((∑ u,F u xs)/(N:ℝ)) := Finset.sum_le_sum (fun xs _ => localBound xs)
       _ = _ := by rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_comm]; simp_rw [hf]; rfl
end Foundations.RSARevealMask
