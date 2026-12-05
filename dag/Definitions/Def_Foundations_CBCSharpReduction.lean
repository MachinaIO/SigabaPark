import Definitions.Def_Foundations_CBCSharpAdaptive

/-! # The adaptive block-oracle reduction of Theorem 6.3, p. 226 -/
namespace Foundations.CBCSharpReduction
open SigabaNeo Cslib Cslib.Crypto EncodedPRF PrefixCBCExpansion

theorem bound (n L Q : ℕ) (D : PMF (Tree (CBCInput n L) (Block n)))
    (admissible : ∀ a, D a ≠ 0 → CBCAdmissible Q a) (F : PMF (Block n → Block n)) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let w := fun G => prob (experiment (D.map expand) G) (·=true)
    (∀ a, D a ≠ 0 → ∀ g, (transcript g (expand a)).2.length ≤ L*Q) ∧
    |acceptance D F - cbcIdealSuccess n L D| ≤ |w F - w U| + (Q:ℝ)^2*(L:ℝ)^2/(2*2^n) := by
  refine ⟨fun a ha g => (run g a).2.trans (Nat.mul_le_mul_left L ((admissible a ha) _).2),?_⟩
  dsimp only
  rw [← law,← law]
  apply (abs_sub_le _ (acceptance D (Probability.PMF.uniformOfFintype (Block n → Block n))) _).trans
  apply add_le_add_right
  have eq : acceptance D (Probability.PMF.uniformOfFintype (Block n → Block n)) = cbcRealSuccess n L D := by
    unfold acceptance experiment
    rw [PMF.bind_map,CarterWegman.prob_true]
    rfl
  rw [eq]
  exact CBCSharpAdaptive.adaptive n Q L D admissible

end Foundations.CBCSharpReduction
