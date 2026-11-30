import Definitions.Def_Foundations_PolyHash
import CslibFrontier.Probability.IID

/-! Equation (9.18). The last block records the two input lengths. The
polynomial starts at zero and every block, including the last, gets a
positive power of the hash key. -/
namespace Foundations.GaloisDigest
open Polynomial Cslib.Probability.PMF
variable {F : Type} [Field F]

noncomputable def coeffs : List F → F[X]
  | [] => 0
  | a::as => coeffs as * X + C a

theorem coeffs_degree (as : List F) : (coeffs as).natDegree ≤ as.length := by
  induction as with
  | nil => simp [coeffs]
  | cons a as ih =>
    rw [coeffs,natDegree_add_C]
    exact natDegree_mul_le.trans (by simp; omega)

theorem degree_nonempty (a : F) (as : List F) : (coeffs (a::as)).natDegree ≤ as.length := by
  induction as generalizing a with
  | nil => simp [coeffs]
  | cons b as ih =>
    rw [coeffs,natDegree_add_C]
    exact natDegree_mul_le.trans (by simp; have := ih b; omega)

theorem injective_fixed (as bs : List F) (hl : as.length = bs.length) (he : coeffs as = coeffs bs) : as = bs := by
  induction as generalizing bs with
  | nil => simpa using hl.symm
  | cons a as ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      change coeffs as * X + C a = coeffs bs * X + C b at he
      have hab : a = b := by simpa using congrArg (fun R : F[X] => R.coeff 0) he
      subst b
      exact congrArg (List.cons a) (ih bs (by simpa using hl)
        (mul_right_cancel₀ X_ne_zero (add_right_cancel he)))

noncomputable def ghash (key : F) (body : List F) (lengthBlock : F) :=
  (X * coeffs (lengthBlock :: body.reverse)).eval key

theorem horner (key : F) (body : List F) (lengthBlock : F) :
    ghash key body lengthBlock = key * (body.foldl (fun y a => y*key+a) 0 * key + lengthBlock) := by
  have fold (xs : List F) : (coeffs xs.reverse).eval key = xs.foldl (fun y a => y*key+a) 0 := by
    induction xs using List.reverseRecOn with
    | nil => simp [coeffs]
    | append_singleton xs a ih => simp [List.foldl_append,coeffs,ih]
  simp [ghash,coeffs,fold]

theorem count [Fintype F] [DecidableEq F] (a b : List F) (u v δ : F)
    (h : u ≠ v ∨ (a.length = b.length ∧ a ≠ b)) :
    (Finset.univ.filter fun k => ghash k a u - ghash k b v = δ).card ≤ max a.length b.length+1 := by
  let A := coeffs (u::a.reverse)
  let B := coeffs (v::b.reverse)
  have hab : A ≠ B := by
    intro he
    rcases h with hh|⟨hl,hh⟩
    · apply hh
      simpa [A,B,coeffs] using congrArg (fun R : F[X] => R.coeff 0) he
    · have he' := injective_fixed _ _ (by simpa using hl : (u::a.reverse).length=(v::b.reverse).length) he
      exact hh (List.reverse_injective (List.cons.inj he').2)
  have hne : X*A-X*B ≠ C δ := by
    intro he
    have hz := congrArg (fun R : F[X] => R.eval 0) he
    simp at hz
    rw [← hz,C_0,sub_eq_zero] at he
    exact hab (mul_left_cancel₀ X_ne_zero he)
  have deg (xs : List F) (w : F) : (X*coeffs (w::xs.reverse)).natDegree ≤ xs.length+1 := by
    have h := degree_nonempty w xs.reverse
    exact natDegree_mul_le.trans (by simp at *; omega)
  have hb := PolyHash.card_eval_eq_le hne (d := max a.length b.length+1)
    ((natDegree_sub_le _ _).trans (max_le ((deg a u).trans (by omega)) ((deg b v).trans (by omega)))) (by simp)
  simpa [ghash,A,B] using hb

end Foundations.GaloisDigest
