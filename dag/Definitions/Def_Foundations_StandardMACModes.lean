import Definitions.Def_Foundations_StandardMACPadding

/-! # ANSI truncation/padding and the independent-mask CMAC variant
The first construction applies 10-star bit padding and truncates the ECBC tag.
The second separates full and padded final blocks before adding the class mask. -/
namespace Foundations.StandardMACModes
open SigabaNeo Cslib EncodedPRF CBCFreshSchedule CBCFreshCollision PrefixCBCExpansion StandardMACPadding
open TruncatedCBC (first)
open DualMaskPrefixGame (words encode)
open MaskedLastPrefix (related)
open RandomPrefixHybrid (source)

theorem ansi_bound {n L Q w : ℕ} (hn : 0<n)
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
  exact TruncatedCBC.security width (ansi n L hn) F G space δ nonneg inner a limit

theorem cmac_bound {M Y : Type} {n : ℕ} (hn : 0<n) [Fintype M] [DecidableEq M]
    [Fintype Y] [Nonempty Y] (parts : M ↪ Parts n) (Q : ℕ) (a : Tree M Y)
    (limit : ∀ f, (transcript f a).2.length ≤ Q) (F : PMF (words (parts.trans ⟨classes hn,classes_inj hn⟩) → Y)) :
    let embed := parts.trans ⟨classes hn,classes_inj hn⟩
    let K := Probability.PMF.uniformOfFintype (Bool → Block n)
    let U := Probability.PMF.uniformOfFintype (words embed → Y)
    let V := Probability.PMF.uniformOfFintype (M → Y)
    let r := fun (u v : words embed) => related u.val v.val
    let w := fun b G => RandomPrefixHybrid.guarded r (encode embed) K G a b
    |prob (source (encode embed) K F) (fun z => (transcript z.2 a).1=true) -
      prob V (fun f => (transcript f a).1=true)| ≤
      max |w false F - w false U| |w true F - w true U| + (Q.choose 2 : ℝ)/2^n := by
  simpa only [BitString.card,Nat.cast_pow,Nat.cast_ofNat] using
    DualMaskPrefixGame.security (parts.trans ⟨classes hn,classes_inj hn⟩) Q a limit F

end Foundations.StandardMACModes
