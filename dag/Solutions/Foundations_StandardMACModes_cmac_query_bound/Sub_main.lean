import Definitions.Def_Foundations_StandardMACModes

open Foundations
open SigabaNeo Cslib EncodedPRF CBCFreshSchedule CBCFreshCollision PrefixCBCExpansion StandardMACPadding
open TruncatedCBC (first)
open DualMaskPrefixGame (words encode)
open MaskedLastPrefix (related)
open RandomPrefixHybrid (source)
open Foundations.StandardMACModes

theorem solution {M Y : Type} {n : ℕ} (hn : 0<n) [Fintype M] [DecidableEq M]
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
  exact Foundations.StandardMACModes.cmac_bound hn parts Q a limit F
