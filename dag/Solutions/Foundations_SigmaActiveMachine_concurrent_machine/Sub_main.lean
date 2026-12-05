import Definitions.Def_Foundations_SigmaActiveMachine

open SigabaNeo Cslib Foundations Foundations.SigmaActiveMachine Foundations.SigmaORView Foundations.SigmaProverFork Foundations.SigmaSelection
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]

/-- A witness-independent two-channel probing phase followed by the compiled replay machine has the fair-bit rewind and hidden-witness separation bounds. -/
theorem solution (R : SigmaProtocol.Relation) (par : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (wi : SigmaProtocol.WitnessIndependent R par J) (B : Machine 2) (y : R.Y)
    (w : I → R.X) (valid : ∀ i,R.rel (w i) y) (i₀ : I)
    (p u v h r : ℕ) (M F : Machine) (μ : PMF (W × W))
    (first : SigmaProtocol.wiOutput R par J B (w i₀) y=μ.map report)
    (state : ∀ i∈μ.support,i.1.length=u ∧ i.2.length=v)
    (resp : ∀ i∈μ.support,∀ c : W,c.length=h → ∀ z∈(M.run (encodeTuple [i.1,i.2,c])).support,z.length=r)
    (ok : W → Bool) (pick : W → Option I)
    (ext : ∀ i∈μ.support,∀ c d : C h,c≠d → ∀ z∈(M.run (encodeTuple [i.1,i.2,List.ofFn c])).support,
      ∀ t∈(M.run (encodeTuple [i.1,i.2,List.ofFn d])).support,
      let l := transcript p i.1 (List.ofFn c) z
      let r := transcript p i.1 (List.ofFn d) t
      ok l=true → ok r=true → ((F.run (encodeTuple [l,r])).map (fun o => (pick o).isSome)) true=1) :
    let D := fun i => (SigmaProtocol.wiOutput R par J B (w i) y).bind (resume p u v h r M F).run
    let ε := (single p h μ M ok true).toReal
    (ε^2-ε/2^h)*(factor (I:=I) false).toReal ≤ (trial D pick false true).toReal := by
  exact Foundations.SigmaActiveMachine.active R par J wi B y w valid i₀ p u v h r M F μ first state resp ok pick ext
