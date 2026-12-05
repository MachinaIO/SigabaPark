import Definitions.Def_Foundations_Sigma

open Foundations SigabaNeo

theorem Foundations.SigmaWitness.conditional_independence
    (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (impl : Impl SigmaProtocol.sig)
    (h : SigmaProtocol.WitnessIndependent R p impl) (A : Machine 2) (y : R.Y)
    (μ : PMF {x // R.rel x y}) (x : {w // R.rel w y}) (s : List Bool) :
    (μ.bind fun w => (SigmaProtocol.wiOutput R p impl A w.val y).map
      (fun out => (w, out))) (x, s) =
      μ x * (μ.bind fun w => SigmaProtocol.wiOutput R p impl A w.val y) s := by
  sorry
