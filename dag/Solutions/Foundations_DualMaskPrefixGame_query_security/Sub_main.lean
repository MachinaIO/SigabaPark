import Definitions.Def_Foundations_DualMaskPrefixGame

open Foundations
open SigabaNeo Cslib EncodedPRF RandomPrefixHybrid MaskedLastPrefix
open Foundations.DualMaskPrefixGame

theorem solution {X M Y : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype M] [DecidableEq M]
    [Fintype Y] [Nonempty Y] (embed : M ↪ DualFinalMask.Msg X) (Q : ℕ) (a : Tree M Y)
    (limit : ∀ f, (transcript f a).2.length ≤ Q) (F : PMF (words embed → Y)) :
    let K := Probability.PMF.uniformOfFintype (Bool → X)
    let U := Probability.PMF.uniformOfFintype (words embed → Y)
    let V := Probability.PMF.uniformOfFintype (M → Y)
    let r := fun (u v : words embed) => related u.val v.val
    let w := fun b G => RandomPrefixHybrid.guarded r (encode embed) K G a b
    |prob (source (encode embed) K F) (fun z => (transcript z.2 a).1=true) -
      prob V (fun f => (transcript f a).1=true)| ≤
      max |w false F - w false U| |w true F - w true U| + (Q.choose 2 : ℝ)/Fintype.card X := by
  exact Foundations.DualMaskPrefixGame.security embed Q a limit F
