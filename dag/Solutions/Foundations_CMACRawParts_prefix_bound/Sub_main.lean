import Definitions.Def_Foundations_CMACRawParts

open Foundations
open SigabaNeo Cslib StandardMACPadding EncodedPRF CBCFreshSchedule PrefixCBCExpansion
open DualMaskPrefixGame (words encode)
open MaskedLastPrefix (related)
open RandomPrefixHybrid (source)
open Foundations.CMACRawParts

theorem solution {Y : Type} [Fintype Y] [Nonempty Y] (n T : ℕ) (hn : 0<n)
    (Q : ℕ) (a : Tree (Relay.WordLe T) Y) (limit : ∀ f,(transcript f a).2.length ≤ Q)
    (F : PMF (words ((embedding n T hn).trans ⟨classes hn,classes_inj hn⟩) → Y)) :
    let embed := (embedding n T hn).trans ⟨classes hn,classes_inj hn⟩
    let K := Probability.PMF.uniformOfFintype (Bool → Block n)
    let U := Probability.PMF.uniformOfFintype (words embed → Y)
    let V := Probability.PMF.uniformOfFintype (Relay.WordLe T → Y)
    let r := fun (u v : words embed) => related u.val v.val
    let w := fun b G => RandomPrefixHybrid.guarded r (encode embed) K G a b
    |prob (source (encode embed) K F) (fun z => (transcript z.2 a).1=true) -
      prob V (fun f => (transcript f a).1=true)| ≤
      max |w false F - w false U| |w true F - w true U| + (Q.choose 2 : ℝ)/2^n := by
  exact Foundations.CMACRawParts.security n T hn Q a limit F
