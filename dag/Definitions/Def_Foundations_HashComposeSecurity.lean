import Definitions.Def_Foundations_HashComposeHybrid
import Definitions.Def_Foundations_HashPairBudget

/-! # Adaptive PRF composition with an almost universal hash
Each unordered pair of distinct inputs on the independent ideal transcript
contributes at most the fixed-message collision probability. -/
namespace Foundations.HashComposeSecurity
open SigabaNeo Cslib HashComposeTrace EncodedPRF MeasureTheory

theorem collision {M X K : Type} [DecidableEq M] (μ : PMF K) (h : K → M → X)
    (ε : ℝ) (pair : ∀ x y, x ≠ y → prob μ (fun k => h k x = h k y) ≤ ε)
    (s : Finset M) :
    prob μ (fun k => ¬ Set.InjOn (h k) (s : Set M)) ≤ (s.card.choose 2 : ℝ)*ε := by
  classical
  letI : MeasurableSpace K := ⊤
  have eq (P : K → Prop) : prob μ P = μ.toMeasure.real {k | P k} := by
    unfold prob Measure.real
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (by trivial)]
  let e := Fintype.equivFin s
  let pairs := (Finset.univ : Finset (Fin (Fintype.card s) × Fin (Fintype.card s))).filter (fun i => i.1 < i.2)
  let E := fun i : Fin (Fintype.card s) × Fin (Fintype.card s) =>
    {k | h k (e.symm i.1).val = h k (e.symm i.2).val}
  have sub : {k | ¬ Set.InjOn (h k) (s : Set M)} ⊆ ⋃ i ∈ pairs, E i := by
    intro k hk
    by_contra hn
    apply hk
    intro x hx y hy he
    by_contra hne
    let i := e ⟨x,hx⟩
    let j := e ⟨y,hy⟩
    have ne : i ≠ j := fun eq => hne (congrArg Subtype.val (e.injective eq))
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact hn (Set.mem_iUnion₂.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩,by simpa [E,i,j] using he⟩)
    · exact hn (Set.mem_iUnion₂.mpr ⟨(j,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩,by simpa [E,i,j] using he.symm⟩)
  rw [eq]
  calc
    _ ≤ _ := measureReal_mono (μ := μ.toMeasure) sub (measure_ne_top _ _)
    _ ≤ _ := measureReal_biUnion_finset_le pairs E
    _ ≤ ∑ _i ∈ pairs, ε := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← eq]
      apply pair
      intro same
      exact (Finset.mem_filter.mp hi).2.ne (e.symm.injective (Subtype.ext same))
    _ = _ := by simp [pairs,Fintype.card_product_filter_lt]

theorem bound {M X Y K : Type} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (μ : PMF K) (h : K → M → X) (a : Tree M Y)
    (F : PMF (X → Y)) (Q : ℕ) (ε : ℝ) (hn : 0 ≤ ε)
    (pair : ∀ x y, x ≠ y → prob μ (fun k => h k x = h k y) ≤ ε)
    (depth : ∀ f, (record f a).2.length ≤ Q) :
    let win := fun (G : PMF (X → Y)) => prob (μ.bind fun k => G.map fun g => (transcript (g ∘ h k) a).1) (·=true)
    let ideal := prob ((Probability.PMF.uniformOfFintype (M → Y)).map fun f => (transcript f a).1) (·=true)
    let U := Probability.PMF.uniformOfFintype (X → Y)
    |win F - ideal| ≤ |win F - win U| + (Q.choose 2 : ℝ)*ε := by
  dsimp only
  apply (abs_sub_le ..).trans
  apply add_le_add_right
  apply HashComposeHybrid.ideal_switch _ _ _ _ (by positivity)
  intro f
  apply (collision μ h ε pair _).trans
  gcongr
  exact (List.toFinset_card_le _).trans (by simpa using depth f)

end Foundations.HashComposeSecurity
