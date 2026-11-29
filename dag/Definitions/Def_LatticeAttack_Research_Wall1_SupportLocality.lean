import Definitions.Def_LatticeAttack_Research_Wall1_ExactSupportReconstruction

set_option autoImplicit true

/-! Missing-label cancellation and cardinal bounds for products of local terms. -/
noncomputable section
namespace SigabaNeo.Wall1.ExactSupportReconstruction
open Finset
open scoped Classical
variable {α ι : Type*}

theorem exactSupport_congr (f g : Finset α → ℝ) (S : Finset α)
    (h : ∀ A ∈ S.powerset, f A = g A) : exactSupport f S = exactSupport g S := by
  unfold exactSupport
  congr 1
  apply sum_congr rfl
  intro A hA
  rw [h A hA]

theorem exactSupport_zero_of_unused (f : Finset α → ℝ) (S : Finset α)
    (a : α) (ha : a ∈ S)
    (hf : ∀ A, f (insert a A) = f A) : exactSupport f S = 0 := by
  have he : S = insert a (S.erase a) := (insert_erase ha).symm
  rw [he, exactSupport_insert f _ a (notMem_erase a S)]
  have hg : (fun A ↦ f (insert a A)) = f := funext hf
  rw [hg, sub_self]

/-- A set-indexed function only observes the labels in B. -/
def SupportedOn (f : Finset α → ℝ) (B : Finset α) : Prop :=
  ∀ A, f A = f (A ∩ B)

theorem supportedOn_unused (f : Finset α → ℝ) (B : Finset α)
    (hf : SupportedOn f B) (a : α) (ha : a ∉ B) (A : Finset α) :
    f (insert a A) = f A := by
  rw [hf (insert a A), hf A]
  congr 1
  ext x
  simp only [mem_inter, mem_insert]
  aesop

theorem exactSupport_zero_of_supportedOn (f : Finset α → ℝ) (B S : Finset α)
    (hf : SupportedOn f B) (hS : ¬ S ⊆ B) : exactSupport f S = 0 := by
  obtain ⟨a,ha,hab⟩ := not_subset.mp hS
  exact exactSupport_zero_of_unused f S a ha (supportedOn_unused f B hf a hab)

theorem exactSupport_local_product_zero (J : Finset ι) (B : ι → Finset α)
    (f : ι → Finset α → ℝ) (hf : ∀ i ∈ J, SupportedOn (f i) (B i))
    (S : Finset α) (hcard : (∑ i ∈ J, (B i).card) < S.card) :
    exactSupport (fun A ↦ ∏ i ∈ J, f i A) S = 0 := by
  have hnot : ¬ S ⊆ J.biUnion B := by
    intro h
    have hle := (card_le_card h).trans (card_biUnion_le)
    omega
  obtain ⟨a,ha,hab⟩ := not_subset.mp hnot
  apply exactSupport_zero_of_unused _ S a ha
  intro A
  apply prod_congr rfl
  intro i hi
  apply supportedOn_unused (f i) (B i) (hf i hi) a
  intro hmem
  exact hab (mem_biUnion.mpr ⟨i,hi,hmem⟩)

theorem exactSupport_finset_sum (J : Finset ι) (f : ι → Finset α → ℝ) (S : Finset α) :
    exactSupport (fun A ↦ ∑ i ∈ J, f i A) S = ∑ i ∈ J, exactSupport (f i) S := by
  simp only [exactSupport, mul_sum]
  rw [sum_comm]

/-- Degree at least the number of observed labels prevents a monomial from
contributing to an exact support larger than the coefficient order. -/
theorem exactSupport_local_monomial_zero (B S : Finset α)
    (f : Finset α → ℝ) (hf : SupportedOn f B) (d n : ℕ)
    (hd : B.card ≤ d) (hn : n < S.card) :
    exactSupport (fun A ↦ PowerSeries.coeff n
      (f A • (PowerSeries.X : PowerSeries ℝ)^d)) S = 0 := by
  by_cases he : n = d
  · subst n
    have hnot : ¬ S ⊆ B := by
      intro h
      have hc := card_le_card h
      omega
    simpa using exactSupport_zero_of_supportedOn f B S hf hnot
  · have hz : (fun A ↦ PowerSeries.coeff n
        (f A • (PowerSeries.X : PowerSeries ℝ)^d)) = fun _ ↦ (0 : ℝ) := by
      funext A
      simp [PowerSeries.coeff_X_pow, he]
    rw [hz]
    simp [exactSupport]

theorem exactSupport_local_polynomial_zero (J : Finset ι) (B : ι → Finset α)
    (f : ι → Finset α → ℝ) (d : ι → ℕ)
    (hf : ∀ i ∈ J, SupportedOn (f i) (B i))
    (hd : ∀ i ∈ J, (B i).card ≤ d i) (S : Finset α) (n : ℕ) (hn : n < S.card) :
    exactSupport (fun A ↦ PowerSeries.coeff n
      (∑ i ∈ J, f i A • (PowerSeries.X : PowerSeries ℝ)^(d i))) S = 0 := by
  simp only [map_sum]
  rw [exactSupport_finset_sum]
  apply sum_eq_zero
  intro i hi
  exact exactSupport_local_monomial_zero (B i) S (f i) (hf i hi) (d i) n (hd i hi) hn

end SigabaNeo.Wall1.ExactSupportReconstruction
#print axioms SigabaNeo.Wall1.ExactSupportReconstruction.exactSupport_local_product_zero
#print axioms SigabaNeo.Wall1.ExactSupportReconstruction.exactSupport_local_polynomial_zero
