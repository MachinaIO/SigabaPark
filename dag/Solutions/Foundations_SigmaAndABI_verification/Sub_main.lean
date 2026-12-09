import Definitions.Def_Foundations_SigmaAndABIRuns

open SigabaNeo Cslib Foundations
open Foundations.SigmaAndABI Foundations.SigmaShares

/-- Verification through the compiled interface. -/
theorem solution (A B : Interface) (pw : W) (h : ℕ) (cs : List Cell)
    (shape : cs.map Cell.layout=spec A B h SigmaProtocol.Alg.verify) (a b : Bool)
    (ml : callL A true cs SigmaProtocol.Alg.verify=PMF.pure (result a))
    (mr : callL B false cs SigmaProtocol.Alg.verify=PMF.pure (result b)) :
    ((implementation A B pw.length h).machine SigmaProtocol.Alg.verify).run (outer cs pw)=PMF.pure (result (a && b)) := by
  exact Foundations.SigmaAndABI.decision A B pw h cs shape a b ml mr
