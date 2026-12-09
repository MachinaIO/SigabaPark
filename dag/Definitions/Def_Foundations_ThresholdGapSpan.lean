import Definitions.Def_Foundations_ThresholdGapGames
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Module.Submodule.Ker

/-! Games 22.9–10. In the coefficient matrix indexed by messages and
Shamir coefficients, a partial signature requests a tagged Vandermonde row.
A product of linear factors gives a separating functional when the target
message has fewer than t distinct compromised or queried points. This tests
the full span, allowing arbitrary linear combinations of earlier queries. -/
namespace Foundations.ThresholdGapSpan
open Polynomial
variable {F M : Type} [Field F] [DecidableEq M] {t : ℕ}
abbrev MatrixRow (F M : Type) (t : ℕ) := M → Fin t → F

def row (m : M) (x : F) : MatrixRow F M t := fun a i => if a=m then x^i.val else 0

noncomputable def test (m : M) (f : Polynomial F) : MatrixRow F M t →ₗ[F] F where
  toFun v := ∑ i : Fin t,f.coeff i.val*v m i
  map_add' u v := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' z u := by simp [Finset.mul_sum,mul_left_comm]

theorem eval_row (m a : M) (x : F) (f : Polynomial F) (hd : f.natDegree<t) :
    test (t:=t) m f (row a x) = if m=a then f.eval x else 0 := by
  by_cases h : m=a
  · simp [test,row,h,f.eval_eq_sum_range' hd]
    exact Fin.sum_univ_eq_sum_range (fun i => f.coeff i*x^i) t
  · simp [test,row,h]

theorem outside (m : M) (L : Finset F) (hz : 0 ∉ L) (ht : L.card<t)
    (seen : Set (M × F)) (hs : ∀ x, (m,x)∈seen → x∈L) :
    row (t:=t) m (0:F) ∉ Submodule.span F ((fun z : M × F => row (t:=t) z.1 z.2) '' seen) := by
  classical
  let f : Polynomial F := ∏ x ∈ L, (X-C x)
  have hd : f.natDegree<t := lt_of_le_of_lt (by
    calc f.natDegree ≤ ∑ x ∈ L, (X-C x : Polynomial F).natDegree := natDegree_prod_le _ _
         _ = L.card := by simp) ht
  have sub : Submodule.span F ((fun z : M × F => row (t:=t) z.1 z.2) '' seen) ≤
      LinearMap.ker (test (t:=t) m f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,x⟩,hx,rfl⟩
    change test m f (row (t:=t) a x) = 0
    rw [eval_row _ _ _ _ hd]
    by_cases h : m=a
    · subst a
      simp only [ite_true,f,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
      exact Finset.prod_eq_zero (hs x hx) (sub_self x)
    · simp [h]
  intro mem
  have he := LinearMap.mem_ker.mp (sub mem)
  rw [eval_row _ _ _ _ hd,if_pos rfl] at he
  have hn : f.eval 0 ≠ 0 := by
    simp only [f,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,zero_sub]
    exact Finset.prod_ne_zero_iff.mpr (fun x hx => neg_ne_zero.mpr (fun h => hz (h ▸ hx)))
  exact hn he

end Foundations.ThresholdGapSpan
