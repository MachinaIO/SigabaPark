import Definitions.Def_LatticeAttack_Research_Wall1_GaussianResidueExpansion
import Definitions.Def_LatticeAttack_Research_Wall1_FourRelationLattice
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option autoImplicit true

/-! Connect the periodized finite-field relation to its integer-lattice theta bound. -/
noncomputable section
namespace SigabaNeo.Wall1.GaussianRelationTheta
open Finset PeriodizedGaussianRelation
abbrev Tuple := ℤ × (ℤ × (ℤ × ℤ))

def tupleEquiv : Tuple ≃ (Fin 4 → ℤ) where
  toFun t := ![t.1,t.2.1,t.2.2.1,t.2.2.2]
  invFun v := (v 0,v 1,v 2,v 3)
  left_inv t := by simp
  right_inv v := by funext i; fin_cases i <;> simp

lemma gaussian_tuple_summable {β : ℝ} (hβ : 0 < β) :
    Summable (fun t : Tuple ↦ Real.exp (-β*((t.1:ℝ)^2+(t.2.1:ℝ)^2+
      (t.2.2.1:ℝ)^2+(t.2.2.2:ℝ)^2))) := by
  let g (x : ℤ) := Real.exp (-β*(x:ℝ)^2)
  have hg : Summable g := summable_int_gauss hβ
  have hp : 0 ≤ g := fun _ ↦ (Real.exp_pos _).le
  have h2 := hg.mul_of_nonneg hg hp hp
  have h3 := hg.mul_of_nonneg h2 hp (fun _ ↦ mul_nonneg (hp _) (hp _))
  have h4 := hg.mul_of_nonneg h3 hp
    (fun _ ↦ mul_nonneg (hp _) (mul_nonneg (hp _) (hp _)))
  apply h4.congr
  intro t
  simp only [g, ← Real.exp_add]
  congr 1
  ring

lemma iterated_eq_tuple (f : Tuple → ℝ) (hf : Summable f) :
    (∑' x, ∑' y, ∑' z, ∑' w, f (x,y,z,w)) = ∑' t, f t := by
  rw [hf.tsum_prod' (fun x ↦ hf.prod_factor x)]
  apply tsum_congr; intro x
  rw [(hf.prod_factor x).tsum_prod' (fun y ↦ (hf.prod_factor x).prod_factor y)]
  apply tsum_congr; intro y
  rw [((hf.prod_factor x).prod_factor y).tsum_prod'
    (fun z ↦ ((hf.prod_factor x).prod_factor y).prod_factor z)]

variable {q : ℕ} [NeZero q]

/-- Exact identification of the periodized relation with all integer congruence solutions. -/
theorem equal_relation_eq_lattice {β : ℝ} (hβ : 0 < β) :
    FiniteFourierRelation.realRelation (weight (q := q) β) 1 1 1 1 =
      ∑' v : FourRelationLattice.Relation q, Real.exp (-β * ∑ i, (v.val i : ℝ)^2) := by
  classical
  let f (t : Tuple) : ℝ :=
    if (t.1 : ZMod q)+t.2.1+t.2.2.1+t.2.2.2 = 0 then
      Real.exp (-β*((t.1:ℝ)^2+(t.2.1:ℝ)^2+(t.2.2.1:ℝ)^2+(t.2.2.2:ℝ)^2)) else 0
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun t ↦ by dsimp [f]; split_ifs <;> positivity)
    (fun t ↦ by dsimp [f]; split_ifs <;> simp [Real.exp_nonneg])
    (gaussian_tuple_summable hβ)
  rw [GaussianResidueExpansion.relation_expansion hβ]
  simp only [one_mul]
  change (∑' x, ∑' y, ∑' z, ∑' w, f (x,y,z,w)) = _
  rw [iterated_eq_tuple f hf]
  trans ∑' v : Fin 4 → ℤ, if (∑ i, (v i : ZMod q)) = 0 then
    Real.exp (-β * ∑ i, (v i : ℝ)^2) else 0
  · rw [← tupleEquiv.tsum_eq]
    apply tsum_congr
    intro t
    simp [f, tupleEquiv, Fin.sum_univ_succ, add_assoc]
  · let S : Set (Fin 4 → ℤ) := {v | (∑ i, (v i : ZMod q)) = 0}
    let e : S ≃ FourRelationLattice.Relation q :=
      { toFun := fun v ↦ ⟨v.val, by simpa only [S, Set.mem_ofPred_eq] using v.property⟩
        invFun := fun v ↦ ⟨v.val, by simpa only [S, Set.mem_ofPred_eq] using v.property⟩
        left_inv := fun v ↦ by rfl
        right_inv := fun v ↦ by rfl }
    calc
      _ = ∑' v : S, Real.exp (-β * ∑ i, (v.val i : ℝ)^2) := by
        simpa only [Set.indicator, Set.mem_ofPred_eq, S] using
          (_root_.tsum_subtype S (fun v ↦ Real.exp (-β * ∑ i, (v i : ℝ)^2))).symm
      _ = _ := e.tsum_eq (fun v ↦ Real.exp (-β * ∑ i, (v.val i : ℝ)^2))

/-- The scalar four-relation Gaussian mass obeys the explicit theta product,
uniformly over every tuple of nonzero coefficients. -/
theorem gaussian_relation_le_theta [Fact (Nat.Prime q)] {β : ℝ} (hβ : 0 < β)
    (a b c d : ZMod q) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    FiniteFourierRelation.realRelation (weight β) a b c d ≤
      thetaFactor (2*β) * thetaFactor (3*β/2) * thetaFactor (4*β/3) *
        thetaFactor (β*(q:ℝ)^2/4) := by
  apply (gaussian_relation_le_equal β a b c d ha hb hc hd).trans
  rw [equal_relation_eq_lattice hβ]
  exact FourRelationLattice.relation_theta_bound q hβ

end SigabaNeo.Wall1.GaussianRelationTheta
#print axioms SigabaNeo.Wall1.GaussianRelationTheta.equal_relation_eq_lattice
#print axioms SigabaNeo.Wall1.GaussianRelationTheta.gaussian_relation_le_theta
