import Definitions.Def_Foundations_RSARevealResidues

/-! # Restricted-domain repeated RSA advantage

Boneh–Shoup Lemma 13.6. The challenge wrapper samples uniform accepted
blinding tables using only the public challenge image. Each table is the
product of the per-slot restricted samples. A permutation to the honest
restricted-root tables is used only in the probability proof. Both the mask
and accepted-table distributions are normalized. -/
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
namespace Foundations.RSARevealExperiment
open RevealInversion RSARevealResidues RSARevealMask
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]
open scoped BigOperators

abbrev Roots (I : Type) {n : ℕ} (e : ℕ) (Y : Finset (Z n)) := {xs : I → Z n // ∀ j, (xs j)^e ∈ Y}
abbrev Blinders (e : ℕ) (Y : Finset (Z n)) (y : Z n) (m : I → Bool) :=
  {z : I → Z n // ∀ j, exposed e y z m j ∈ Y}

def reindex (e : ℕ) (Y : Finset (Z n)) (r : (Z n)ˣ) (m : I → Bool) :
    Blinders e Y ((r:Z n)^e) m ≃ Roots I e Y where
  toFun z := ⟨changeTable r m z.1,by intro j; have h := z.2 j; rw [presented] at h; exact h⟩
  invFun xs := ⟨(changeTable r m).symm xs.1,by intro j; simpa [presented] using xs.2 j⟩
  left_inv z := Subtype.ext (Equiv.symm_apply_apply ..)
  right_inv x := Subtype.ext (Equiv.apply_symm_apply ..)

noncomputable def score (e : ℕ) (A : Strategy I (Z n) (Z n)) (t : ℕ) (y : Z n)
    (m : I → Bool) (z : I → Z n) : ℝ :=
  if wins (·^e) y (attack e A t y z m) then 1 else 0

theorem weighted (p q e Q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e)
    (A : Strategy I (Z n) (Z n)) (t : ℕ) (r : (Z n)ˣ) (Y : Finset (Z n)) (hY : 0∉Y)
    (hQ : ∀ (xs : Roots I e Y) i v l, run A (fun j => (xs.val j)^e) (fun j => some (xs.val j)) t [] =
      some ((i,v),l) → (l.map Prod.fst).toFinset.card ≤ Q) :
    (∑ xs : Roots I e Y, if (real (·^e) A t xs.val).isSome then (1 : ℝ) else 0) ≤
    (2.72 : ℝ)*(Q+1) * ((∑ u : I → Fin (Q+1), ∑ z : Blinders e Y ((r:Z n)^e) (flag Q u),
      score e A t ((r:Z n)^e) (flag Q u) z.val) / (Fintype.card (I → Fin (Q+1)) : ℝ)) := by
  classical
  let N := Fintype.card (I → Fin (Q+1))
  let F := fun (u : I → Fin (Q+1)) (xs : Roots I e Y) =>
    score e A t ((r:Z n)^e) (flag Q u) ((reindex e Y r (flag Q u)).symm xs).val
  have hf (u) : (∑ xs, F u xs) = ∑ z : Blinders e Y ((r:Z n)^e) (flag Q u),
      score e A t ((r:Z n)^e) (flag Q u) z.val :=
    (reindex e Y r (flag Q u)).symm.sum_comp (fun z => score e A t ((r:Z n)^e) (flag Q u) z.val)
  have hn' : (0:ℝ) < N := by dsimp [N]; positivity
  have pos (u xs) : 0 ≤ F u xs := by simp [F,score]; split_ifs <;> norm_num
  have localBound (xs : Roots I e Y) :
      (if (real (·^e) A t xs.val).isSome then (1:ℝ) else 0) ≤ 2.72*(Q+1)*((∑ u,F u xs)/(N:ℝ)) := by
    by_cases hwin : (real (·^e) A t xs.val).isSome
    · rw [if_pos hwin]
      unfold real at hwin
      cases hr : run A ((·^e) ∘ xs.val) (fun j => some (xs.val j)) t [] with
      | none => simp [hr] at hwin
      | some res =>
        obtain ⟨⟨j,x⟩,l⟩ := res
        have hi : j ∉ l.map Prod.fst ∧ x^e = (xs.val j)^e := by
          by_cases h : j ∈ l.map Prod.fst <;> simp_all
        let seen := (l.map Prod.fst).toFinset
        have hj : j ∉ seen := by simpa [seen] using hi.1
        apply (transcript_probability Q j seen hj (hQ xs j x l hr)).trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_right _ hn'.le
        have hsum : (∑ u ∈ masks Q j seen, F u xs) = (masks Q j seen).card := by
          calc _ = ∑ _u ∈ masks Q j seen, (1 : ℝ) := by
                     apply Finset.sum_congr rfl
                     intro u hu
                     obtain ⟨hmark,hs⟩ := (mask_iff Q j seen hj u).mp hu
                     let z := (reindex e Y r (flag Q u)).symm xs
                     have hreal : changeTable r (flag Q u) z.val = xs.val := Equiv.apply_symm_apply ..
                     have him : exposed e ((r:Z n)^e) z.val (flag Q u) = (·^e) ∘ xs.val := by
                       rw [presented,hreal]; rfl
                     have hh := RSARevealResidues.success p q e hp hq hne hn he hepos A t r (flag Q u)
                       z.val j x l (by simpa [him,hreal] using hr) (by simp [flag,hmark])
                       (fun a ha => by simp [flag,hs a (by simpa [seen] using ha)])
                       (by simpa [him] using hi.2) (fun hz => hY (hz ▸ z.2 j))
                     obtain ⟨v,hv,hp'⟩ := hh
                     change score e A t ((r:Z n)^e) (flag Q u) z.val = 1
                     simp [score,wins,hv,hp']
               _ = _ := by simp
        rw [← hsum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => pos i xs)
    · rw [if_neg hwin]
      exact mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg (fun i _ => pos i xs)) hn'.le)
  calc _ ≤ ∑ xs : Roots I e Y, 2.72*(Q+1)*((∑ u,F u xs)/(N:ℝ)) := Finset.sum_le_sum (fun xs _ => localBound xs)
       _ = _ := by rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_comm]; simp_rw [hf]; rfl

/-- A uniform restricted root table gives independent uniform images in Y. -/
noncomputable def toImages (e : ℕ) (Y : Finset (Z n)) (h : Function.Bijective (fun x : Z n => x^e)) :
    Roots I e Y ≃ (I → Y) where
  toFun xs j := ⟨(xs.val j)^e,xs.2 j⟩
  invFun ys := ⟨fun j => (Equiv.ofBijective _ h).symm (ys j).val,fun j => by
    change (Equiv.ofBijective _ h) ((Equiv.ofBijective _ h).symm (ys j).val) ∈ Y
    simp⟩
  left_inv xs := by apply Subtype.ext; funext j; apply (Equiv.ofBijective _ h).symm_apply_apply
  right_inv ys := by funext j; apply Subtype.ext; apply (Equiv.ofBijective _ h).apply_symm_apply

noncomputable def repeated (e : ℕ) (A : Strategy I (Z n) (Z n)) (t : ℕ) (Y : Finset (Z n)) :=
  (∑ xs : Roots I e Y, if (real (·^e) A t xs.val).isSome then (1:ℝ) else 0) / Fintype.card (Roots I e Y)

/-- The single-challenge experiment. The acceptance predicate for proposals
uses the public image and the mask, including on nonunit proposals. -/
noncomputable def single (Q e : ℕ) (A : Strategy I (Z n) (Z n)) (t : ℕ) (Y : Finset (Z n)) (y : Z n) : ℝ := by
  classical
  exact if IsUnit y then (∑ u : I → Fin (Q+1),
    (∑ z : Blinders e Y y (flag Q u), score e A t y (flag Q u) z.val) /
      Fintype.card (Blinders e Y y (flag Q u))) / Fintype.card (I → Fin (Q+1))
    else if (ThresholdRSAThreeResidues.publicRoot e y)^e=y then 1 else 0

theorem normalized (p q e Q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e)
    (A : Strategy I (Z n) (Z n)) (t : ℕ) (root : Z n) (Y : Finset (Z n)) (hY : 0∉Y)
    (hQ : ∀ (xs : Roots I e Y) i v l, run A (fun j => (xs.val j)^e) (fun j => some (xs.val j)) t [] =
      some ((i,v),l) → (l.map Prod.fst).toFinset.card ≤ Q) :
    repeated e A t Y ≤ 2.72*(Q+1)*single Q e A t Y (root^e) := by
  classical
  by_cases hu : IsUnit root
  · let r := hu.unit
    have hr : (r:Z n)=root := hu.unit_spec
    rw [←hr,single,if_pos (r.isUnit.pow _),repeated]
    let C : ℝ := Fintype.card (Roots I e Y)
    have hs (u : I → Fin (Q+1)) : (Fintype.card (Blinders e Y ((r:Z n)^e) (flag Q u)):ℝ)=C :=
      congrArg Nat.cast (Fintype.card_congr (reindex e Y r (flag Q u)))
    simp_rw [hs]
    rw [← Finset.sum_div]
    have h := div_le_div_of_nonneg_right (weighted p q e Q hp hq hne hn he hepos A t r Y hY hQ)
      (show 0≤C by dsimp [C]; positivity)
    apply h.trans_eq
    ring
  · have hy : ¬IsUnit (root^e) := fun h => hu ((isUnit_pow_iff hepos.ne').mp h)
    have hrec := ThresholdRSAThreeResidues.key_law p q e hp hq hne he hn
    have hx : ThresholdRSAThreeResidues.publicRoot e (root^e)=root := by
      rw [ThresholdRSAThreeResidues.publicRoot_correct p q e hp hq hn hrec.1 _ hy,hrec.2]
    rw [single,if_neg hy,hx,if_pos rfl,mul_one]
    apply le_trans (b := (1:ℝ))
    · unfold repeated
      apply div_le_one_of_le₀ _ (by positivity)
      calc _ ≤ ∑ _ : Roots I e Y, (1:ℝ) := Finset.sum_le_sum (fun i _ => by split_ifs <;> norm_num)
           _ = _ := by simp
    · have h : (0:ℝ)≤Q := by positivity
      linarith

end Foundations.RSARevealExperiment
