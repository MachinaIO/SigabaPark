import Definitions.Def_Foundations_Sigma

open Foundations SigabaNeo

theorem solution
    (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (impl : Impl SigmaProtocol.sig)
    (h : SigmaProtocol.WitnessIndependent R p impl) (A : Machine 2) (y : R.Y)
    (μ : PMF {x // R.rel x y}) (x : {w // R.rel w y}) (s : List Bool) :
    (μ.bind fun w => (SigmaProtocol.wiOutput R p impl A w.val y).map
      (fun out => (w, out))) (x, s) =
      μ x * (μ.bind fun w => SigmaProtocol.wiOutput R p impl A w.val y) s := by
  classical
  have heq : (fun w : {w // R.rel w y} => SigmaProtocol.wiOutput R p impl A w.val y) =
      fun _ => SigmaProtocol.wiOutput R p impl A x.val y := by
    funext w
    exact h A y w.val x.val w.property x.property
  conv_rhs => rw [heq, PMF.bind_const]
  rw [PMF.bind_apply, tsum_eq_single x]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single s]
    · simp
    · intro t ht
      simp [Ne.symm ht]
  · intro w hw
    rw [PMF.map_apply]
    simp [Ne.symm hw]
