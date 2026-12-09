import Definitions.Def_Foundations_SigmaActiveFork

open Cslib Cslib.Probability SigabaNeo Foundations Foundations.SigmaCompose Foundations.SigmaImpersonation Foundations.SigmaSelection Foundations.SigmaActiveFork
variable {C X T Z I : Type} [Fintype C] [Nonempty C] [DecidableEq C] [Fintype I] [Nonempty I] [DecidableEq I] (label : X → I)

/-- Theorems 19.22 and 19.23, conditioned on the public key. Starting from the concurrent machine probe output, a two-run extractor recovers a valid witness of a different label with the collision-adjusted rewinding bound. -/
theorem solution (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (wi : SigmaProtocol.WitnessIndependent R p J) (M : Machine 2) (u : R.Y)
    (w : I → R.X) (hw : ∀ i,R.rel (w i) u) (i₀ : I)
    (P' : Protocol C X R.Y T Z) (A' : Adversary C R.Y T Z (List Bool) 1) (hs : P'.Sound) :
    let probe' := fun i => SigmaProtocol.wiOutput R p J M (w i) u
    let ε := (Forking.accept ((probe' i₀).map (u,·)) (run P' A') true).toReal
    (ε^2 - ε / Fintype.card C)*(factor (I:=I) false).toReal ≤
      (trial (replay P' A' u probe') (readLabel P' label) false true).toReal := by
  exact concurrent label R p J wi M u w hw i₀ P' A' hs
