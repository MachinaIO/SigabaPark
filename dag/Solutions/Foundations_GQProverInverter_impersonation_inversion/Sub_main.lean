import Definitions.Def_Foundations_GQProverInverter

open SigabaNeo Cslib Foundations
open SigabaNeo.Lattices.Algo Foundations.SigmaORView Foundations.GQProverInverter
open Foundations.SigmaProverFork hiding inverter

/-- Two independent challenges on the saved first move of a GQ prover yield an RSA root. -/
theorem solution (w v h n e y : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w) (he : e<2^w) (hp : e.Prime)
    (A M : Machine) (μ : PMF (W × W)) (first : A.run (toBits w y)=μ.map report)
    (st : ∀ i∈μ.support,i.1.length=w ∧ i.2.length=v)
    (resp : ∀ i∈μ.support,∀ c : W,c.length=h →
      ∀ z∈(M.run (encodeTuple [encodeTuple [toBits w y,i.1],i.2,c])).support,z.length=w) :
    let x := toBits w y
    let ε := (single (w-h) h (μ.map (publicState x)) M (GQMachineRewind.ok w n e y) true).toReal
    ε^2-ε/2^h ≤ (((inverter w v h n e A M).run x).map (GQMachineRewind.root w n e y) true).toReal := by
  exact Foundations.GQProverInverter.security w v h n e y hn hw he hp A M μ first st resp
