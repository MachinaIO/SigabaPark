import Definitions.Def_Foundations_Impl_ThresholdRSASplit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exercise 22.9(c). Two independent additive splittings of the RSA inverse
exponent give three servers their respective exponent pairs. Any two servers
can combine partial inversions. Knowing the RSA preimage of an honestly
generated ciphertext suffices to simulate every server reply from the
exponents of any one server. -/
set_option maxHeartbeats 1500000
namespace Foundations.ThresholdRSAThree

def keys (d u v : ℤ) : Fin 3 → ℤ × ℤ :=
  fun i => if i=1 then (u-d,v) else if i=2 then (u,v-d) else (u,v)

def response {n : ℕ} (c : (ZMod n)ˣ) (k : ℤ × ℤ) := (c^k.1,c^k.2)

def combine {n : ℕ} (i j : Fin 3) (x y : (ZMod n)ˣ × (ZMod n)ˣ) :=
  if i=1 then y.1/x.1 else if j=1 then x.1/y.1 else if i=2 then y.2/x.2 else x.2/y.2

theorem recover {n : ℕ} (d u v : ℤ) (c : (ZMod n)ˣ) (i j : Fin 3) (h : i≠j) :
    combine i j (response c (keys d u v i)) (response c (keys d u v j)) = c^d := by
  fin_cases i <;> fin_cases j <;> simp_all [combine,keys,response,div_eq_mul_inv,← zpow_sub]

def simulate {n : ℕ} (i : Fin 3) (k : ℤ × ℤ) (c m : (ZMod n)ˣ) : Fin 3 → (ZMod n)ˣ × (ZMod n)ˣ :=
  let x := if i=1 then c^k.1*m else c^k.1
  let y := if i=2 then c^k.2*m else c^k.2
  fun j => if j=1 then (x/m,y) else if j=2 then (x,y/m) else (x,y)

theorem simulate_real {n : ℕ} (d u v : ℤ) (c : (ZMod n)ˣ) (i : Fin 3) :
    simulate i (keys d u v i) c (c^d) = fun j => response c (keys d u v j) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [simulate,keys,response,div_eq_mul_inv,zpow_sub]

/-- Test acceptance for one damaged exponent, averaged over its other independent mask. -/
noncomputable def observe (n d : ℕ) (i : Fin 3) (test : ℤ × ℤ → ℝ) :=
  if i=1 then ThresholdRSASplit.testShare n d (fun x => ThresholdRSASplit.testShare n 0 (fun y => test (x,y)))
  else ThresholdRSASplit.testShare n (if i=2 then d else 0)
    (fun y => ThresholdRSASplit.testShare n 0 (fun x => test (x,y)))

private theorem bounded_test (n : ℕ) (hn : 0<n) (f : ℤ → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ ThresholdRSASplit.testShare n 0 f ∧ ThresholdRSASplit.testShare n 0 f ≤ 1 := by
  unfold ThresholdRSASplit.testShare
  refine ⟨div_nonneg (Finset.sum_nonneg (fun _ _ => (hf _).1)) (sq_nonneg _),?_⟩
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ ∑ _ ∈ Finset.range (n^2), (1:ℝ) := Finset.sum_le_sum (fun _ _ => (hf _).2)
    _ = _ := by simp

theorem single_view_bound (n d : ℕ) (hn : 0<n) (i : Fin 3) (test : ℤ × ℤ → ℝ)
    (h : ∀ z, 0 ≤ test z ∧ test z ≤ 1)
    (bias : ∀ f : ℤ → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
      |ThresholdRSASplit.testShare n d f - ThresholdRSASplit.testShare n 0 f| ≤ (d:ℝ)/n^2) :
    |observe n d i test - observe n 0 i test| ≤ (d:ℝ)/n^2 := by
  fin_cases i
  · simp [observe]; positivity
  · simpa [observe] using bias _ (fun x => bounded_test n hn _ (fun y => h (x,y)))
  · simpa [observe] using bias _ (fun y => bounded_test n hn _ (fun x => h (x,y)))

end Foundations.ThresholdRSAThree
