import Definitions.Def_Foundations_PrefixCBCExpansion

open Foundations
open Cslib Crypto SigabaNeo EncodedPRF
open Foundations.PrefixCBCExpansion

theorem solution (n L Q : ℕ) (D : PMF (Tree (CBCInput n L) (Block n)))
    (admissible : ∀ a, D a ≠ 0 → CBCAdmissible Q a) (F : PMF (Block n → Block n)) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let w := fun G => prob (experiment (D.map expand) G) (·=true)
    (∀ a, D a ≠ 0 → ∀ g, (transcript g (expand a)).2.length ≤ L*Q) ∧
    |acceptance D F - cbcIdealSuccess n L D| ≤ |w F - w U| + (Q:ℝ)^2*(L:ℝ)^2/2^n := by
  exact Foundations.PrefixCBCExpansion.prefix_bound n L Q D admissible F
