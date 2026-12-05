import Definitions.Def_Foundations_StandardMACModes

open Foundations
open SigabaNeo Cslib EncodedPRF CBCFreshSchedule CBCFreshCollision PrefixCBCExpansion StandardMACPadding
open TruncatedCBC (first)
open DualMaskPrefixGame (words encode)
open MaskedLastPrefix (related)
open RandomPrefixHybrid (source)
open Foundations.StandardMACModes

theorem solution {n L Q w : ℕ} (hn : 0<n)
    (width : w ≤ n) (F G : PMF (Block n → Block n))
    (space : (L+1)*Q < 2^n) (δ : ℝ) (nonneg : 0 ≤ δ)
    (inner : ∀ a : Tree (Block n) (Block n), (∀ g, (transcript g a).2.length ≤ ((L+1)+1)*Q) →
      |prob (experiment (PMF.pure a) F) (·=true) - prob (experiment (PMF.pure a)
        (Probability.PMF.uniformOfFintype (Block n → Block n))) (·=true)| ≤ δ)
    (a : Tree (Relay.WordLe (n*L)) (Block w)) (limit : ∀ f, (transcript f a).2.length ≤ Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let R := Probability.PMF.uniformOfFintype (Relay.WordLe (n*L) → Block w)
    let win := fun (D : PMF (Block n → Block n)) => prob (F.bind fun g => D.map fun f =>
      (transcript (first width ∘ f ∘ tag g ∘ ansi n L hn) a).1) (·=true)
    |win G - prob (R.map fun f => (transcript f a).1) (·=true)| ≤ |win G - win U| +
      (δ + (Q:ℝ)^2*(((L+1)+1:ℕ):ℝ)^2/2^n + (Q.choose 2 : ℝ)/2^n) := by
  exact Foundations.StandardMACModes.ansi_bound hn width F G space δ nonneg inner a limit
