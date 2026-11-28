import Definitions.Def_LatticeAttack_Research_Wall1_GaussianRelationTheta
import Definitions.Def_LatticeAttack_Research_Wall1_FiniteGaussianChernoff

set_option autoImplicit true

/-! Finite scalar and vector counts for four-term modular relations. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SigabaNeo.Wall1.FiniteFourRelationBound
open Finset GaussianRelationTheta PeriodizedGaussianRelation
open scoped Classical
variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]

def energy (t : Tuple) : ℝ :=
  (t.1:ℝ)^2+(t.2.1:ℝ)^2+(t.2.2.1:ℝ)^2+(t.2.2.2:ℝ)^2

def satisfies (a b c d : ZMod q) (t : Tuple) : Prop :=
  a*(t.1 : ZMod q)+b*(t.2.1 : ZMod q)+c*(t.2.2.1 : ZMod q)+d*(t.2.2.2 : ZMod q)=0

def thetaProduct (q : ℕ) (β : ℝ) : ℝ :=
  thetaFactor (2*β)*thetaFactor (3*β/2)*thetaFactor (4*β/3)*thetaFactor (β*(q:ℝ)^2/4)

lemma thetaProduct_nonneg (q : ℕ) (β : ℝ) : 0 ≤ thetaProduct q β := by
  unfold thetaProduct thetaFactor
  positivity

/-- Any finite scalar alphabet satisfying a nonzero-coefficient relation has this partition bound.
No centeredness restriction or injectivity modulo q is needed. -/
theorem scalar_sum_le_theta {β : ℝ} (hβ : 0 < β) (S : Finset Tuple)
    (a b c d : ZMod q) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hS : ∀ t ∈ S, satisfies a b c d t) :
    (∑ t ∈ S, Real.exp (-β*energy t)) ≤ thetaProduct q β := by
  let f (t : Tuple) := if satisfies a b c d t then Real.exp (-β*energy t) else 0
  have hs : Summable f := Summable.of_nonneg_of_le
    (fun t ↦ by dsimp [f]; split_ifs <;> positivity)
    (fun t ↦ by dsimp [f]; split_ifs <;> simp [energy, Real.exp_nonneg])
    (gaussian_tuple_summable hβ)
  have he : (∑ t ∈ S, Real.exp (-β*energy t)) = ∑ t ∈ S, f t := by
    apply sum_congr rfl
    intro t ht
    simp only [f, hS t ht, ite_true]
  rw [he]
  apply (hs.sum_le_tsum S (fun _ _ ↦ by dsimp [f]; split_ifs <;> positivity)).trans
  have hx : FiniteFourierRelation.realRelation (weight β) a b c d =
      (∑' x, ∑' y, ∑' z, ∑' w, f (x,y,z,w)) := by
    rw [GaussianResidueExpansion.relation_expansion hβ]
    apply tsum_congr; intro x
    apply tsum_congr; intro y
    apply tsum_congr; intro z
    apply tsum_congr; intro w
    dsimp only [f, satisfies, energy]
    split_ifs <;> simp_all
  rw [iterated_eq_tuple f hs] at hx
  rw [← hx]
  exact gaussian_relation_le_theta hβ a b c d ha hb hc hd

/-- A vector family obeying the same relation in each coordinate has a uniform Chernoff count. -/
theorem card_le_theta_power (N : ℕ) (S : Finset (Fin N → Tuple))
    (L β : ℝ) (hβ : 0 < β) (a b c d : ZMod q)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hrel : ∀ x ∈ S, ∀ i, satisfies a b c d (x i))
    (hE : ∀ x ∈ S, (∑ i, energy (x i)) ≤ L) :
    (S.card : ℝ) ≤ Real.exp (β*L) * (thetaProduct q β)^N := by
  let A : Finset Tuple := S.biUnion (fun x ↦ univ.image x)
  have hA (x : S) (i : Fin N) : x.val i ∈ A :=
    mem_biUnion.mpr ⟨x.val, x.property, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  let encode (x : S) : Fin N → A := fun i ↦ ⟨x.val i, hA x i⟩
  have hinj : Function.Injective encode := by
    intro x y h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  let U : Finset (Fin N → A) := univ.image encode
  have hcard : U.card = S.card := by
    rw [card_image_of_injective _ hinj]
    simp
  have hU : ∀ x ∈ U, (∑ i, energy (x i).val) ≤ L := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact hE v.val v.property
  have h := FiniteGaussianChernoff.card_le_exp_partition N
    (fun t : A ↦ energy t.val) U L β hβ.le hU
  rw [hcard] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ (Real.exp_pos _).le))
  have hAS : ∀ t ∈ A, satisfies a b c d t := by
    intro t ht
    obtain ⟨x, hx, hi⟩ := mem_biUnion.mp ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp hi
    exact hrel x hx i
  have hcoe := sum_coe_sort A (fun t : Tuple ↦ Real.exp (-β*energy t))
  exact hcoe.le.trans (scalar_sum_le_theta hβ A a b c d ha hb hc hd hAS)

end SigabaNeo.Wall1.FiniteFourRelationBound
#print axioms SigabaNeo.Wall1.FiniteFourRelationBound.scalar_sum_le_theta
#print axioms SigabaNeo.Wall1.FiniteFourRelationBound.card_le_theta_power
