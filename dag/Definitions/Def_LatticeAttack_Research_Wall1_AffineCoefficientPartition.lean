import Definitions.Def_LatticeAttack_Research_Wall1_RawSextupleChernoff

set_option autoImplicit true

/-! Exact finite scalar partitions for a fixed affine coefficient matrix. -/
noncomputable section
namespace SigabaNeo.Wall1.AffineCoefficientPartition
open Finset RawPrefixOccupancy CenteredPrefixOccupancy OrderedFiberTuples
open scoped Classical

abbrev Scalar (h : ℕ) := Fin h → ↥(Icc (-1664 : ℤ) 1664)

def satisfies {h r : ℕ} (a : Fin r → Fin h) (c : Fin h → Fin r → ZMod 3329)
    (v : Scalar h) : Prop := ∀ i, ((v i).val : ZMod 3329) = ∑ j, c i j * ((v (a j)).val : ZMod 3329)

def energy {h : ℕ} (v : Scalar h) : ℝ := ∑ j, ((v j).val : ℝ)^2

def partition {h r : ℕ} (a : Fin r → Fin h) (c : Fin h → Fin r → ZMod 3329)
    (β : ℝ) : ℝ := ∑ v : {v : Scalar h // satisfies a c v}, Real.exp (-β * energy v.val)

/-- Full-coordinate reconstruction, retaining one coefficient matrix for every coordinate. -/
def reconstructs {k h r : ℕ} {T : Finset (Candidate k)}
    (a : Fin r → Fin h) (c : Fin h → Fin r → ZMod 3329)
    (e : orderedTuples T h) : Prop := ∀ l i,
      (rawFullVector (e i).val l : ZMod 3329) =
        ∑ j, c i j * (rawFullVector (e (a j)).val l : ZMod 3329)

/-- The actual bounded-energy family is controlled by the exact fixed-coefficient partition.
No uniform analytic upper bound for that partition is assumed here. -/
theorem fixed_coefficient_card_le {k h r : ℕ} (R β : ℝ) (hβ : 0 ≤ β)
    (S : Finset (orderedTuples (centeredBall k R) h))
    (a : Fin r → Fin h) (c : Fin h → Fin r → ZMod 3329)
    (hrel : ∀ e ∈ S, reconstructs a c e) :
    (S.card : ℝ) ≤ Real.exp (h * β * R^2) * (partition a c β)^(400+k) := by
  let encode (e : S) : Fin (400+k) → {v : Scalar h // satisfies a c v} :=
    fun l ↦ ⟨fun i ↦ ⟨rawFullVector (e.val i).val l,
      mem_Icc.mpr ((rawFullVector_centered_energy _ (e.val i).property).1 l)⟩,
      fun i ↦ hrel e.val e.property l i⟩
  have hinj : Function.Injective encode := by
    intro e f hef
    apply Subtype.ext
    apply rawTupleCoordinates_injective
    funext l i
    exact congrArg (fun v ↦ (v.val i).val) (congrFun hef l)
  let U := univ.image encode
  have hc : U.card = S.card := by simp [U, card_image_of_injective _ hinj]
  have hE : ∀ x ∈ U, (∑ l, energy (x l).val) ≤ h*R^2 := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := mem_image.mp hx
    dsimp only [encode, energy]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : Fin h, R^2 :=
        sum_le_sum (fun i _ ↦ (rawFullVector_centered_energy _ (e.val i).property).2)
      _ = _ := by simp
  have hb := FiniteGaussianChernoff.card_le_exp_partition (400+k)
    (fun v : {v : Scalar h // satisfies a c v} ↦ energy v.val) U (h*R^2) β hβ hE
  rw [hc] at hb
  convert hb using 1 <;> first | rfl | congr 2 <;> ring

end SigabaNeo.Wall1.AffineCoefficientPartition
#print axioms SigabaNeo.Wall1.AffineCoefficientPartition.fixed_coefficient_card_le
