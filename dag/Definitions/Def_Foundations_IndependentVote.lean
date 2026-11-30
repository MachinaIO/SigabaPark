import Definitions.Def_Foundations_BlockCipher
import Mathlib.Probability.Moments.SubGaussian

/-! Finite-sample majority error for independent observations at one fixed key. -/
namespace Foundations.IndependentVote
open MeasureTheory ProbabilityTheory
open scoped BigOperators

def miss {α : Type*} (vote : α → Bool) (target : Bool) (x : α) : ℝ :=
  if vote x = target then 0 else 1

def bad {α : Type*} (t : ℕ) (vote : α → Bool) (target : Bool) : Set (Fin t → α) :=
  {xs | (t : ℝ)/2 ≤ ∑ i, miss vote target (xs i)}

theorem tail {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (t : ℕ) (ht : 0<t) (vote : α → Bool) (target : Bool) (hv : Measurable vote)
    (ε : ℝ) (hε : 0≤ε) (hb : (∫ x, miss vote target x ∂μ) ≤ 1/2-ε) :
    (Measure.pi (fun _ : Fin t => μ)).real (bad t vote target) ≤ Real.exp (-(t : ℝ)*ε^2/2) := by
  let V := miss vote target
  let m := ∫ x, V x ∂μ
  let P := Measure.pi (fun _ : Fin t => μ)
  have hV : Measurable V := by
    exact Measurable.ite (hv (measurableSet_singleton target)) measurable_const measurable_const
  have hi : iIndepFun (fun i : Fin t => fun xs : Fin t → α => V (xs i)-m) P :=
    iIndepFun_pi (X := fun _ : Fin t => fun x => V x-m) (fun _ => (hV.sub_const m).aemeasurable)
  have sg (i : Fin t) : HasSubgaussianMGF (fun xs : Fin t → α => V (xs i)-m) 1 P := by
    have hme : Measurable (fun xs : Fin t → α => V (xs i)) := hV.comp (measurable_pi_apply i)
    have ran : ∀ᵐ xs ∂P, V (xs i) ∈ Set.Icc (-1:ℝ) 1 := Filter.Eventually.of_forall fun xs => by
      dsimp [V,miss];split <;> constructor <;> norm_num
    have h := hasSubgaussianMGF_of_mem_Icc hme.aemeasurable ran
    have em : (∫ xs, V (xs i) ∂P) = m := by
      rw [← integral_map (measurable_pi_apply i).aemeasurable hV.aestronglyMeasurable]
      exact congrArg (fun ν => ∫ x, V x ∂ν) (measurePreserving_eval (fun _ : Fin t => μ) i).map_eq
    rw [em] at h
    convert h using 1 <;> norm_num
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ) hi
    (c := fun _ => 1) (fun i _ => sg i) (mul_nonneg (Nat.cast_nonneg t) hε)
  have incl : bad t vote target ⊆ {xs : Fin t → α | (t:ℝ)*ε ≤ ∑ i, (V (xs i)-m)} := by
    intro xs hx
    change (t : ℝ)/2 ≤ ∑ i, V (xs i) at hx
    simp only [Set.mem_setOf_eq,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change m ≤ 1/2-ε at hb
    nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg t)]
  refine (measureReal_mono incl).trans (h.trans_eq ?_)
  congr 1
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have ht' : (t : ℝ)≠0 := by positivity
  push_cast
  field_simp
  <;> ring

def parity {n : ℕ} (mask : Finset (Fin n)) (w : Fin n → Bool) :=
  (List.ofFn (fun i => decide (i ∈ mask) && w i)).foldl Bool.xor false

def linearVote {n : ℕ} (π : BlockCipher.Perms n) (u v : Finset (Fin n)) (x : Fin n → Bool) :=
  xor (parity u x) (parity v (π x))

noncomputable def uniform (n : ℕ) : Measure (Fin n → Bool) := (Cslib.Probability.PMF.uniformOfFintype _).toMeasure

instance (n : ℕ) : IsProbabilityMeasure (uniform n) := by unfold uniform;infer_instance

theorem linear_tail (n k t : ℕ) (ht : 0<t) (cipher : (Fin k → Bool) → BlockCipher.Perms n)
    (key : Fin k → Bool) (u v : Finset (Fin n)) (s : Finset (Fin k)) (ε : ℝ) (hε : 0≤ε)
    (bias : (∫ x, miss (linearVote (cipher key) u v) (parity s key) x ∂uniform n) ≤ 1/2-ε) :
    (Measure.pi (fun _ : Fin t => uniform n)).real (bad t (linearVote (cipher key) u v) (parity s key)) ≤
      Real.exp (-(t : ℝ)*ε^2/2) :=
  tail _ _ ht _ _ (measurable_of_finite _) _ hε bias

end Foundations.IndependentVote
