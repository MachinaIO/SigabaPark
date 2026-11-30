import Definitions.Def_Foundations_CBCSharpCollision

open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule
open CBCFreshCollision
open Foundations.CBCSharpCollision

theorem solution {n L Q : ℕ} (m : Fin Q ↪ Input n L) (space : L*Q < 2^n) (F : PMF (Block n → Block n)) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    (∀ g, (transcript g (expand (probe m))).2.length ≤ (L+1)*Q) ∧
    prob F (fun g => ¬ Function.Injective (tag g ∘ m)) ≤ |baseWin m F - baseWin m U| +
      (Q:ℝ)^2 * ((L+1:ℕ):ℝ)^2 / (2*2^n) + (Q.choose 2 : ℝ)/2^n := by
  exact Foundations.CBCSharpCollision.bound m space F
