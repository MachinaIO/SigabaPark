import Definitions.Def_Foundations_SigmaParsedWitnessEvent

namespace Foundations.SigmaParsedWitness
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed
open SigmaBookRetryMass (Chal Continue)
open SigmaBookSnapshot (Q Log)
noncomputable def replay {R : Relation} (p : Params) (V : Interface) (u : Context R)
    (q : Q) (s : Log) (k : Continue) (old : Chal p.chalLen) :=
  (Probability.PMF.uniformOfFintype (Chal p.chalLen)).bind fun e =>
    (SigmaBookRetryMass.run p.chalLen q s k e).bind fun res => extractRun p V u (List.ofFn old) (List.ofFn e) res.1
theorem comparison {R : Relation} (p : Params) (V : Interface) (br : Branch R p V) (sound : SpecialSound R p V.impl)
    (u : Context R) (q : Q) (s : Log) (k : Continue) (old : Chal p.chalLen)
    (ht : u.t.length=V.commit) (hz : u.z.length=V.response) (ok : Accepting p V.impl u.y u.t (List.ofFn old) u.z) :
    ((replay p V u q s k old).map (valid (R:=R) u.y))=
      (Probability.PMF.uniformOfFintype (Chal p.chalLen)).bind fun e =>
        (SigmaBookRetryMass.run p.chalLen q s k e).map fun z => decide (old≠e) && eligible p V u (List.ofFn e) z.1 := by
  rw [replay,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext e
  rw [PMF.map_bind,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext z
  simpa only [Function.comp_apply,ne_eq,List.ofFn_inj] using one p V br sound u (List.ofFn old) (List.ofFn e) z.1 ht
    (by simp [IsChal]) (by simp [IsChal]) hz ok
end Foundations.SigmaParsedWitness
