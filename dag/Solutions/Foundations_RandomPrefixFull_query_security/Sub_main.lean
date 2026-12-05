import Definitions.Def_Foundations_RandomPrefixFull

open Foundations
open SigabaNeo Cslib EncodedPRF RandomPrefixGuard RandomPrefixHybrid
open Foundations.RandomPrefixFull

theorem solution {K M X Y : Type} [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M]
    [Fintype Y] [Nonempty Y] (μ : PMF K) (e : K → M → X) (r : X → X → Prop) (refl : ∀ x,r x x) (sym : Symmetric r)
    (ε : ℝ) (hn : 0 ≤ ε) (pair : ∀ x y, x ≠ y → prob μ (fun k => r (e k x) (e k y)) ≤ ε)
    (Q : ℕ) (a : Tree M Y) (depth : ∀ f, (transcript f a).2.length ≤ Q) (F : PMF (X → Y)) :
    let U := Probability.PMF.uniformOfFintype (X → Y)
    let V := Probability.PMF.uniformOfFintype (M → Y)
    let w := fun b G => guarded r (fun k => e k) μ G a b
    |prob (source (fun k => e k) μ F) (fun z => (transcript z.2 a).1=true) -
      prob V (fun f => (transcript f a).1=true)| ≤
      max |w false F - w false U| |w true F - w true U| + (Q.choose 2 : ℝ)*ε := by
  exact Foundations.RandomPrefixFull.security μ e r refl sym ε hn pair Q a depth F
