import Definitions.Def_Foundations_TruncatedCBC

open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision HashComposeTrace
open Foundations.TruncatedCBC

theorem solution {M : Type} [Fintype M] [DecidableEq M] {n L Q w : ℕ}
    (width : w ≤ n) (pad : M ↪ Input n L) (F G : PMF (Block n → Block n))
    (space : L*Q < 2^n) (δ : ℝ) (hn : 0 ≤ δ)
    (inner : ∀ a : Tree (Block n) (Block n), (∀ g, (transcript g a).2.length ≤ (L+1)*Q) →
      |prob (experiment (PMF.pure a) F) (·=true) - prob (experiment (PMF.pure a)
        (Probability.PMF.uniformOfFintype (Block n → Block n))) (·=true)| ≤ δ)
    (a : Tree M (Block w)) (limit : ∀ f, (transcript f a).2.length ≤ Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let R := Probability.PMF.uniformOfFintype (M → Block w)
    let win := fun (D : PMF (Block n → Block n)) => prob (F.bind fun g => D.map fun f =>
      (transcript (first width ∘ f ∘ tag g ∘ pad) a).1) (·=true)
    |win G - prob (R.map fun f => (transcript f a).1) (·=true)| ≤ |win G - win U| +
      (δ + (Q:ℝ)^2*((L+1:ℕ):ℝ)^2/2^n + (Q.choose 2 : ℝ)/2^n) := by
  exact Foundations.TruncatedCBC.security width pad F G space δ hn inner a limit
