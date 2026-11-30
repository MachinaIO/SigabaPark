import Definitions.Def_Foundations_SigmaProverSecurity

open SigabaNeo Cslib Foundations
open Foundations.SigmaProverFork Foundations.SigmaORView

/-- An actual two-stage prover gives a special-soundness inverter with loss determined by its fair challenge bits. -/
theorem solution (p u v h r : ℕ) (A M F : Machine) (x : W) (μ : PMF (W × W))
    (first : A.run x=μ.map report) (state : ∀ i∈μ.support,i.1.length=u ∧ i.2.length=v)
    (resp : ∀ i∈μ.support,∀ c : W,c.length=h → ∀ z∈(M.run (encodeTuple [i.1,i.2,c])).support,z.length=r)
    (ok win : W → Bool)
    (ext : ∀ i∈μ.support,∀ c d : C h,c≠d → ∀ z∈(M.run (encodeTuple [i.1,i.2,List.ofFn c])).support,
      ∀ t∈(M.run (encodeTuple [i.1,i.2,List.ofFn d])).support,
      let l := transcript p i.1 (List.ofFn c) z
      let r := transcript p i.1 (List.ofFn d) t
      ok l=true → ok r=true → ((F.run (encodeTuple [l,r])).map win) true=1) :
    let ε := (single p h μ M ok true).toReal
    ε^2-ε/2^h ≤ (((inverter p u v h r A M F).run x).map win true).toReal := by
  exact Foundations.SigmaProverFork.security p u v h r A M F x μ first state resp ok win ext
