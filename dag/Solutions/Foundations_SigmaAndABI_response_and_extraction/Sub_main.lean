import Definitions.Def_Foundations_SigmaAndABIRuns

open SigabaNeo Cslib Foundations
open Foundations.SigmaAndABI

/-- Response and extraction through the compiled interface. -/
theorem solution (A B : Interface) (pw : W) (h : ℕ) (cs : List Cell) (i : SigmaProtocol.Alg)
    (kind : i=SigmaProtocol.Alg.respond ∨ i=SigmaProtocol.Alg.extract)
    (shape : cs.map Cell.layout=spec A B h i) (μ ν : PMF W)
    (ml : callL A true cs i=μ.map one) (mr : callL B false cs i=ν.map one)
    (sl : ∀ z∈μ.support,z.length=(if i=SigmaProtocol.Alg.respond then A.response else A.witness))
    (sr : ∀ z∈ν.support,z.length=(if i=SigmaProtocol.Alg.respond then B.response else B.witness)) :
    ((implementation A B pw.length h).machine i).run (outer cs pw)=SigmaCompose.pair μ ν resultPair := by
  exact Foundations.SigmaAndABI.singles A B pw h cs i kind shape μ ν ml mr sl sr
