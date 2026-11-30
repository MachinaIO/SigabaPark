import Definitions.Def_Foundations_DigestMAC

/-! # Signatures from identity-based encryption (Theorem 15.9)
A signature on an identity is its extraction key. Verification encrypts a
uniform plaintext for that identity and tests whether the supplied key
decrypts it. The reduction forwards each signing query as one extraction,
then uses one left/right encryption query on the fresh forged identity.
-/
namespace Foundations.IBEKeySign
open Foundations.DigestMAC
variable {I K M C R : Type} [DecidableEq I] [DecidableEq M] [Fintype M] [Nonempty M]
variable (A : R → Forger I K) (extract : R → ℕ → I → K)
    (enc : R → I → M → C) (dec : R → K → C → Option M)

def logAt (r : R) := run (extract r) (A r) 0
def valid (r : R) := (logAt A extract r).1.1 ∉ (logAt A extract r).2.map Prod.fst

def result (r : R) (t : M) :=
  let z := (logAt A extract r).1
  dec r z.2 (enc r z.1 t)

open Classical in
noncomputable def vote (r : R) (t guess : M) : ℝ :=
  if valid A extract r ∧ result A extract enc dec r t = some guess then 1 else 0

variable [Fintype R] [Nonempty R]
noncomputable def forgery := (∑ r : R, ∑ t : M, vote A extract enc dec r t t) /
  ((Fintype.card R : ℝ)*Fintype.card M)

noncomputable def leftRight (b : Bool) :=
  (∑ r : R, ∑ t : M, ∑ guess : M, vote A extract enc dec r (if b then guess else t) guess) /
    ((Fintype.card R : ℝ)*Fintype.card M*Fintype.card M)

theorem real_win : leftRight A extract enc dec true = forgery A extract enc dec := by
  classical
  unfold leftRight forgery
  simp only [ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  field_simp

theorem fake_win : leftRight A extract enc dec false ≤ 1/(Fintype.card M : ℝ) := by
  classical
  have row (r : R) (t : M) : (∑ guess : M, vote A extract enc dec r t guess) ≤ 1 := by
    by_cases h : valid A extract r
    · cases e : result A extract enc dec r t with
      | none => simp [vote,h,e]
      | some x => simp [vote,h,e]
    · simp [vote,h]
  have all : (∑ r : R, ∑ t : M, ∑ guess : M, vote A extract enc dec r t guess) ≤
      (Fintype.card R : ℝ)*Fintype.card M := by
    calc _ ≤ ∑ _r : R, ∑ _t : M, (1:ℝ) := Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun t _ => row r t
         _ = _ := by simp
  unfold leftRight
  apply (div_le_iff₀ (by positivity)).mpr
  have hM : (Fintype.card M : ℝ) ≠ 0 := by positivity
  calc _ ≤ (Fintype.card R : ℝ) * Fintype.card M := all
       _ = _ := by field_simp [hM]

theorem advantage :
    forgery A extract enc dec ≤ |leftRight A extract enc dec true-leftRight A extract enc dec false| +
      1/(Fintype.card M : ℝ) := by
  have h := le_abs_self (leftRight A extract enc dec true-leftRight A extract enc dec false)
  rw [real_win] at h ⊢
  linarith [fake_win A extract enc dec]

end Foundations.IBEKeySign
