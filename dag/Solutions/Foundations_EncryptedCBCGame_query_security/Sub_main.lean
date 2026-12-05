import Definitions.Def_Foundations_EncryptedCBCGame

open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision HashComposeTrace
open Foundations.EncryptedCBCGame

theorem solution {n L Q : ℕ} (F G : PMF (Block n → Block n)) (space : L*Q < 2^n)
    (δ : ℝ) (hn : 0 ≤ δ)
    (prf : ∀ a : Tree (Block n) (Block n), (∀ g, (transcript g a).2.length ≤ (L+1)*Q) →
      |prob (experiment (PMF.pure a) F) (·=true) - prob (experiment (PMF.pure a)
        (Probability.PMF.uniformOfFintype (Block n → Block n))) (·=true)| ≤ δ)
    (a : Tree (Input n L) (Block n)) (depth : ∀ f, (record f a).2.length ≤ Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Input n L → Block n)
    let w := fun (D : PMF (Block n → Block n)) => prob (F.bind fun g => D.map fun f =>
      (transcript f (forward (tag g) a)).1) (·=true)
    (∀ g f, (transcript f (forward (tag g) a)).2.length ≤ Q) ∧
    |w G - prob (V.map fun f => (transcript f a).1) (·=true)| ≤ |w G - w U| +
      (δ + (Q:ℝ)^2*((L+1:ℕ):ℝ)^2/2^n + (Q.choose 2 : ℝ)/2^n) := by
  exact Foundations.EncryptedCBCGame.security F G space δ hn prf a depth
