import Definitions.Def_Foundations_Impl_BatchKDF
import Definitions.Def_Foundations_CramerShoup_Kit

/-! # Reusing a public matrix for conditionally independent secrets
The conditional source distributions may depend on information exposed to the
adversary. Every use invokes the previously verified five-tape matrix evaluator. -/

namespace Foundations.ConditionalKDF
open SigabaNeo Cslib

noncomputable def game {Y : Finset (List Bool)} (sec n m : ℕ) (hne : Y.Nonempty)
    (hl : ∀ y ∈ Y, y.length=n) (side : PMF (List Bool))
    (src : List Bool → List (PMF Y)) (b : Bool) (A : Machine) :=
  let p := MatrixKDF.params sec n m Y hne
  let I := LeftoverKDF.impl (MatrixKDF.evaluator sec n m Y hne hl)
  side.bind fun i => BatchKDF.game p I b (src i) i A

theorem advantage (sec n m t : ℕ) (Y : Finset (List Bool)) (hne : Y.Nonempty)
    (hl : ∀ y ∈ Y, y.length=n) (side : PMF (List Bool)) (src : List Bool → List (PMF Y))
    (γ : ℝ) (ht : ∀ i ∈ side.support, (src i).length ≤ t)
    (hm : ∀ i ∈ side.support, ∀ μ ∈ src i, ∀ y, (μ y).toReal ≤ γ) (A : Machine) :
    |((game sec n m hne hl side src false A) true).toReal -
      ((game sec n m hne hl side src true A) true).toReal| ≤
      t * (Real.sqrt ((2:ℝ)^m*γ)/2) := by
  unfold game
  rw [← PMF.toOuterMeasure_apply_singleton,← PMF.toOuterMeasure_apply_singleton]
  apply CSKit.abs_outer_bind_sub_le
  intro i hi
  simp only [PMF.toOuterMeasure_apply_singleton]
  exact (BatchKDF.matrix_advantage sec n m Y hne hl γ (src i) (hm i hi) i A).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ht i hi) (by positivity))

/-- A pointwise min-entropy bound and a concrete output budget imply security
against every machine. The bit count is stated without logarithms. -/
theorem secure (sec n m t e : ℕ) (Y : Finset (List Bool)) (hne : Y.Nonempty)
    (hl : ∀ y ∈ Y, y.length=n) (side : PMF (List Bool)) (src : List Bool → List (PMF Y))
    (ht : ∀ i ∈ side.support, (src i).length ≤ t)
    (hm : ∀ i ∈ side.support, ∀ μ ∈ src i, ∀ y, (μ y).toReal ≤ 1/(2:ℝ)^e)
    (bits : t^2 * 2^(sec+m) ≤ 4 * 2^e) (A : Machine) :
    IndistBits sec A.cost ((game sec n m hne hl side src false A) true).toReal
      ((game sec n m hne hl side src true A) true).toReal := by
  have h := advantage sec n m t Y hne hl side src _ ht hm A
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,div_pow,Real.sq_sqrt (by positivity)] at hh
  have hp : (0:ℝ) < 2^e := by positivity
  have hb : (t:ℝ)^2 * (2:ℝ)^sec * (2:ℝ)^m ≤ 4 * (2:ℝ)^e := by
    rw [pow_add] at bits
    exact_mod_cast (by simpa [Nat.mul_assoc] using bits :
      t^2*2^sec*2^m ≤ 4*2^e)
  unfold IndistBits
  refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^sec)).trans ?_
  apply le_trans _ (by exact_mod_cast A.one_le_cost : (1:ℝ) ≤ A.cost)
  field_simp
  nlinarith

/-- Repeated calls use one stored evaluator description and at most t clocks. -/
theorem reuse_cost (sec n m t : ℕ) (Y : Finset (List Bool)) (hne : Y.Nonempty)
    (hl : ∀ y ∈ Y, y.length = n) :
    let p := MatrixKDF.params sec n m Y hne
    let M := (LeftoverKDF.impl (MatrixKDF.evaluator sec n m Y hne hl)).machine KDF.Alg.eval
    t*M.time + M.descLen ≤ max 1 t * MatrixKDF.bound (KDF.paramsWord p).length n m := by
  intro p M
  have hc := (LeftoverKDF.cost_eq (MatrixKDF.evaluator sec n m Y hne hl)).le.trans
    (MatrixKDF.cost_le sec n m Y hne hl)
  change M.time + M.descLen ≤ MatrixKDF.bound (KDF.paramsWord p).length n m at hc
  refine le_trans ?_ (Nat.mul_le_mul_left (max 1 t) hc)
  rw [Nat.mul_add]
  apply Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right _ _))
  exact Nat.le_mul_of_pos_left _ (by omega)

end Foundations.ConditionalKDF
