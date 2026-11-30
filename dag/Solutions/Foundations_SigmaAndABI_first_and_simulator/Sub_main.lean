import Definitions.Def_Foundations_SigmaAndABIRuns

open SigabaNeo Cslib Foundations
open Foundations.SigmaAndABI Foundations.SigmaORView

/-- First and simulator through the compiled interface. -/
theorem solution (A B : Interface) (pw : W) (h : ℕ) (cs : List Cell) (i : SigmaProtocol.Alg)
    (kind : i=SigmaProtocol.Alg.commit ∨ i=SigmaProtocol.Alg.simulate)
    (shape : cs.map Cell.layout=spec A B h i) (μ ν : PMF (W × W))
    (ml : callL A true cs i=μ.map report) (mr : callL B false cs i=ν.map report)
    (sl : ∀ z∈μ.support,z.1.length=A.commit ∧ z.2.length=(if i=SigmaProtocol.Alg.commit then A.state else A.response))
    (sr : ∀ z∈ν.support,z.1.length=B.commit ∧ z.2.length=(if i=SigmaProtocol.Alg.commit then B.state else B.response)) :
    ((implementation A B pw.length h).machine i).run (outer cs pw)=SigmaCompose.pair μ ν SigmaAndHonest.assembled := by
  exact Foundations.SigmaAndABI.two A B pw h cs i kind shape μ ν ml mr sl sr
