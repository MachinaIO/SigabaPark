import Definitions.Def_LatticeAttack_Research_Wall1_CandidateInputTriples

set_option autoImplicit true

/-! Exact fourth-order distinct-input counting by the equality partitions of four indices. -/
noncomputable section
namespace SigabaNeo.Wall1.CandidateInputPairs
open Finset OrderedFiberTuples
open scoped Classical
variable {α β : Type*} [DecidableEq β]

/-- Fourth power sum of input-fiber sizes. -/
def inputFourthSum (T : Finset α) (f : α → β) : ℕ :=
  ∑ s ∈ T.image f, ((T.filter fun z ↦ f z = s).card)^4

/-- All four inputs equal: this includes every candidate repetition. -/
theorem same_input_quadruples_card (T : Finset α) (f : α → β) :
    (((T ×ˢ T) ×ˢ (T ×ˢ T)).filter fun p ↦
      f p.1.1 = f p.1.2 ∧ f p.1.2 = f p.2.1 ∧ f p.2.1 = f p.2.2).card =
      inputFourthSum T f := by
  let S := ((T ×ˢ T) ×ˢ (T ×ˢ T)).filter fun p ↦
    f p.1.1 = f p.1.2 ∧ f p.1.2 = f p.2.1 ∧ f p.2.1 = f p.2.2
  have hmap : (S : Set ((α × α) × (α × α))).MapsTo
      (fun p ↦ f p.1.1) (T.image f) := by
    intro p hp
    exact mem_image_of_mem f (mem_product.mp (mem_product.mp (mem_filter.mp hp).1).1).1
  change S.card = _
  rw [card_eq_sum_card_fiberwise hmap]
  unfold inputFourthSum
  apply sum_congr rfl
  intro s hs
  have hfiber : (S.filter fun p ↦ f p.1.1 = s) =
      ((T.filter fun z ↦ f z = s) ×ˢ (T.filter fun z ↦ f z = s)) ×ˢ
        ((T.filter fun z ↦ f z = s) ×ˢ (T.filter fun z ↦ f z = s)) := by
    ext p
    simp only [S, mem_filter, mem_product]
    constructor <;> intro h <;> aesop
  rw [hfiber, card_product, card_product]
  ring

private def sum4 (T : Finset α) (F : α → α → α → α → ℝ) : ℝ :=
  ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, F a b c d

private lemma sum4_swap12 (T : Finset α) (F : α → α → α → α → ℝ) :
    sum4 T F = sum4 T (fun a b c d ↦ F b a c d) := by
  unfold sum4
  rw [sum_comm]

private lemma sum4_swap23 (T : Finset α) (F : α → α → α → α → ℝ) :
    sum4 T F = sum4 T (fun a b c d ↦ F a c b d) := by
  unfold sum4
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]

private lemma sum4_swap34 (T : Finset α) (F : α → α → α → α → ℝ) :
    sum4 T F = sum4 T (fun a b c d ↦ F a b d c) := by
  unfold sum4
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [sum_comm]

private lemma sum4_add (T : Finset α) (F G : α → α → α → α → ℝ) :
    sum4 T (fun a b c d ↦ F a b c d + G a b c d) = sum4 T F + sum4 T G := by
  simp only [sum4, sum_add_distrib]

private lemma sum4_sub (T : Finset α) (F G : α → α → α → α → ℝ) :
    sum4 T (fun a b c d ↦ F a b c d - G a b c d) = sum4 T F - sum4 T G := by
  simp only [sum4, sum_sub_distrib]

private lemma sum4_mul (T : Finset α) (r : ℝ) (F : α → α → α → α → ℝ) :
    sum4 T (fun a b c d ↦ r * F a b c d) = r * sum4 T F := by
  simp only [sum4, mul_sum]

private lemma sum4_const (T : Finset α) (r : ℝ) :
    sum4 T (fun _ _ _ _ ↦ r) = (T.card : ℝ)^4 * r := by
  simp [sum4]
  ring

private lemma sum_pair (T : Finset α) (f : α → β) :
    (∑ a ∈ T, ∑ b ∈ T, if f a = f b then (1 : ℝ) else 0) = inputSquareSum T f := by
  have h := same_input_pairs_card T f
  have hc : ((((T ×ˢ T).filter fun p ↦ f p.1 = f p.2).card : ℝ)) =
      inputSquareSum T f := by exact_mod_cast h
  rw [← hc]
  simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, apply_ite, Nat.cast_zero, sum_filter, sum_product]

private lemma sum_triple (T : Finset α) (f : α → β) :
    (∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T,
      if f a = f b ∧ f b = f c then (1 : ℝ) else 0) = inputCubeSum T f := by
  have h := same_input_triples_card T f
  have hc : (((((T ×ˢ T) ×ˢ T).filter fun p ↦
      f p.1.1 = f p.1.2 ∧ f p.1.2 = f p.2).card : ℝ)) = inputCubeSum T f := by
    exact_mod_cast h
  rw [← hc]
  simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, apply_ite, Nat.cast_zero, sum_filter, sum_product]

private lemma sum_four_equal (T : Finset α) (f : α → β) :
    sum4 T (fun a b c d ↦
      if f a = f b ∧ f b = f c ∧ f c = f d then (1 : ℝ) else 0) =
        inputFourthSum T f := by
  have h := same_input_quadruples_card T f
  have hc : (((((T ×ˢ T) ×ˢ (T ×ˢ T)).filter fun p ↦
      f p.1.1 = f p.1.2 ∧ f p.1.2 = f p.2.1 ∧ f p.2.1 = f p.2.2).card : ℝ)) =
      inputFourthSum T f := by exact_mod_cast h
  rw [← hc]
  simp only [sum4, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, apply_ite, Nat.cast_zero, sum_filter, sum_product]

private lemma sum4_pair12 (T : Finset α) (f : α → β) :
    sum4 T (fun a b _ _ ↦ if f a = f b then (1 : ℝ) else 0) =
      (T.card : ℝ)^2 * inputSquareSum T f := by
  simp only [sum4, sum_const, nsmul_eq_mul, ← mul_sum]
  rw [sum_pair]
  ring

private lemma sum4_triple123 (T : Finset α) (f : α → β) :
    sum4 T (fun a b c _ ↦ if f a = f b ∧ f b = f c then (1 : ℝ) else 0) =
      (T.card : ℝ) * inputCubeSum T f := by
  simp only [sum4, sum_const, nsmul_eq_mul, ← mul_sum]
  rw [sum_triple]

private lemma sum4_pair_pairs (T : Finset α) (f : α → β) :
    sum4 T (fun a b c d ↦ if f a = f b ∧ f c = f d then (1 : ℝ) else 0) =
      (inputSquareSum T f : ℝ)^2 := by
  have hi (a b c d : α) :
      (if f a = f b ∧ f c = f d then (1 : ℝ) else 0) =
      (if f a = f b then (1 : ℝ) else 0) * (if f c = f d then (1 : ℝ) else 0) := by
    split_ifs <;> simp_all
  simp only [sum4, hi, ← mul_sum]
  rw [sum_pair]
  simp only [← sum_mul]
  rw [sum_pair, pow_two]

/-- Exact fourth-order inclusion-exclusion on the full ordered product. -/
theorem different_input_quadruples_card_real (T : Finset α) (f : α → β) :
    ((((T ×ˢ T) ×ˢ (T ×ˢ T)).filter fun p ↦
      f p.1.1 ≠ f p.1.2 ∧ f p.1.1 ≠ f p.2.1 ∧ f p.1.1 ≠ f p.2.2 ∧
      f p.1.2 ≠ f p.2.1 ∧ f p.1.2 ≠ f p.2.2 ∧ f p.2.1 ≠ f p.2.2).card : ℝ) =
      (T.card : ℝ)^4 - 6 * (T.card : ℝ)^2 * inputSquareSum T f +
        3 * (inputSquareSum T f : ℝ)^2 + 8 * T.card * inputCubeSum T f -
        6 * inputFourthSum T f := by
  have h12 := sum4_pair12 T f
  have h13 := (sum4_swap23 T (fun a b _ _ ↦ if f a = f b then (1 : ℝ) else 0)).symm.trans h12
  have h14 := (sum4_swap34 T (fun a _ c _ ↦ if f a = f c then (1 : ℝ) else 0)).symm.trans h13
  have h23 := (sum4_swap12 T (fun a _ c _ ↦ if f a = f c then (1 : ℝ) else 0)).symm.trans h13
  have h24 := (sum4_swap12 T (fun a _ _ d ↦ if f a = f d then (1 : ℝ) else 0)).symm.trans h14
  have h34 := (sum4_swap23 T (fun _ b _ d ↦ if f b = f d then (1 : ℝ) else 0)).symm.trans h24
  have h123 := sum4_triple123 T f
  have h124 := (sum4_swap34 T
    (fun a b c _ ↦ if f a = f b ∧ f b = f c then (1 : ℝ) else 0)).symm.trans h123
  have h134 := (sum4_swap23 T
    (fun a b _ d ↦ if f a = f b ∧ f b = f d then (1 : ℝ) else 0)).symm.trans h124
  have h234 := (sum4_swap12 T
    (fun a _ c d ↦ if f a = f c ∧ f c = f d then (1 : ℝ) else 0)).symm.trans h134
  have h12_34 := sum4_pair_pairs T f
  have h13_24 := (sum4_swap23 T
    (fun a b c d ↦ if f a = f b ∧ f c = f d then (1 : ℝ) else 0)).symm.trans h12_34
  have h14_23 := (sum4_swap34 T
    (fun a b c d ↦ if f a = f c ∧ f b = f d then (1 : ℝ) else 0)).symm.trans h13_24
  have hp (a b c d : α) :
      (if f a ≠ f b ∧ f a ≠ f c ∧ f a ≠ f d ∧
        f b ≠ f c ∧ f b ≠ f d ∧ f c ≠ f d then (1 : ℝ) else 0) =
      1 - ((if f a = f b then 1 else 0) + (if f a = f c then 1 else 0) +
        (if f a = f d then 1 else 0) + (if f b = f c then 1 else 0) +
        (if f b = f d then 1 else 0) + (if f c = f d then 1 else 0)) +
      ((if f a = f b ∧ f c = f d then 1 else 0) +
        (if f a = f c ∧ f b = f d then 1 else 0) +
        (if f a = f d ∧ f b = f c then 1 else 0)) +
      2 * ((if f a = f b ∧ f b = f c then 1 else 0) +
        (if f a = f b ∧ f b = f d then 1 else 0) +
        (if f a = f c ∧ f c = f d then 1 else 0) +
        (if f b = f c ∧ f c = f d then 1 else 0)) -
      6 * (if f a = f b ∧ f b = f c ∧ f c = f d then 1 else 0) := by
    by_cases hab : f a = f b <;> by_cases hac : f a = f c <;>
      by_cases had : f a = f d <;> by_cases hbc : f b = f c <;>
      by_cases hbd : f b = f d <;> by_cases hcd : f c = f d <;> simp_all <;> norm_num
  have hs := congrArg (sum4 T) (funext fun a ↦ funext fun b ↦
    funext fun c ↦ funext fun d ↦ hp a b c d)
  simp only [sum4_add, sum4_sub, sum4_mul, sum4_const, h12, h13, h14, h23, h24, h34,
    h123, h124, h134, h234, h12_34, h13_24, h14_23, sum_four_equal] at hs
  have hc : ((((T ×ˢ T) ×ˢ (T ×ˢ T)).filter fun p ↦
      f p.1.1 ≠ f p.1.2 ∧ f p.1.1 ≠ f p.2.1 ∧ f p.1.1 ≠ f p.2.2 ∧
      f p.1.2 ≠ f p.2.1 ∧ f p.1.2 ≠ f p.2.2 ∧ f p.2.1 ≠ f p.2.2).card : ℝ) =
      sum4 T (fun a b c d ↦ if f a ≠ f b ∧ f a ≠ f c ∧ f a ≠ f d ∧
        f b ≠ f c ∧ f b ≠ f d ∧ f c ≠ f d then (1 : ℝ) else 0) := by
    simp only [sum4, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, apply_ite, Nat.cast_zero, sum_filter, sum_product]
  rw [hc, hs]
  ring

/-- Four distinct-input embeddings are exactly the ordered product quadruples. -/
theorem ordered_distinct_input_quadruples_card (T : Finset α) (f : α → β) :
    ((univ : Finset (orderedTuples T 4)).filter
      (fun e ↦ Function.Injective (fun i ↦ f (e i).val))).card =
    (((T ×ˢ T) ×ˢ (T ×ˢ T)).filter fun p ↦
      f p.1.1 ≠ f p.1.2 ∧ f p.1.1 ≠ f p.2.1 ∧ f p.1.1 ≠ f p.2.2 ∧
      f p.1.2 ≠ f p.2.1 ∧ f p.1.2 ≠ f p.2.2 ∧ f p.2.1 ≠ f p.2.2).card := by
  apply card_bij (fun e _ ↦ (((e 0).val, (e 1).val), ((e 2).val, (e 3).val)))
  · intro e he
    have hi := (mem_filter.mp he).2
    simp only [mem_filter, mem_product]
    refine ⟨⟨⟨(e 0).property, (e 1).property⟩, ⟨(e 2).property, (e 3).property⟩⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro h; have := hi h; norm_num at this
  · intro a ha b hb h
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    fin_cases i
    · exact congrArg (fun p ↦ p.1.1) h
    · exact congrArg (fun p ↦ p.1.2) h
    · exact congrArg (fun p ↦ p.2.1) h
    · exact congrArg (fun p ↦ p.2.2) h
  · intro p hp
    rcases mem_filter.mp hp with ⟨hmem, hab, hac, had, hbc, hbd, hcd⟩
    rcases mem_product.mp hmem with ⟨habmem, hcdmem⟩
    rcases mem_product.mp habmem with ⟨hamem, hbmem⟩
    rcases mem_product.mp hcdmem with ⟨hcmem, hdmem⟩
    let v : Fin 4 → T :=
      ![⟨p.1.1, hamem⟩, ⟨p.1.2, hbmem⟩, ⟨p.2.1, hcmem⟩, ⟨p.2.2, hdmem⟩]
    have hv : Function.Injective (fun i ↦ f (v i).val) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [v, eq_comm]
    let e : orderedTuples T 4 := ⟨v, fun _ _ h ↦ hv (congrArg (fun z : T ↦ f z.val) h)⟩
    exact ⟨e, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩

/-- Exact fourth-order count in the ordered factorial-moment index format. -/
theorem ordered_distinct_input_quadruples_card_real (T : Finset α) (f : α → β) :
    (((univ : Finset (orderedTuples T 4)).filter
      (fun e ↦ Function.Injective (fun i ↦ f (e i).val))).card : ℝ) =
      (T.card : ℝ)^4 - 6 * (T.card : ℝ)^2 * inputSquareSum T f +
        3 * (inputSquareSum T f : ℝ)^2 + 8 * T.card * inputCubeSum T f -
        6 * inputFourthSum T f := by
  rw [ordered_distinct_input_quadruples_card]
  exact different_input_quadruples_card_real T f

end SigabaNeo.Wall1.CandidateInputPairs
#print axioms SigabaNeo.Wall1.CandidateInputPairs.same_input_quadruples_card
#print axioms SigabaNeo.Wall1.CandidateInputPairs.different_input_quadruples_card_real
#print axioms SigabaNeo.Wall1.CandidateInputPairs.ordered_distinct_input_quadruples_card_real
