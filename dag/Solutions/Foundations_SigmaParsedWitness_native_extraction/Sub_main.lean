import Definitions.Def_Foundations_SigmaParsedWitnessMachine

namespace Foundations.SigmaParsedWitness
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed SigmaReplayRecord

theorem _root_.solution {R : Relation} (p : Params) (V : Interface) (br : Branch R p V)
    (u : Context R) (old e ans : Word) (ht : u.t.length=V.commit) (hz : u.z.length=V.response)
    (ho : IsChal p old) (he : IsChal p e) (ne : old≠e) (good : eligible p V u e ans=true) :
    let k := SigmaReplayWitness.transcriptPrefix V (R:=R) u.y u.t
    let z := slot u.B u.j.val V.response ans
    (SigmaReplayExtractTape.machine k.length p.chalLen V.response (2*V.witness+1) (V.impl.machine Alg.extract)).run
      (encodeTuple (fields true k old u.z++fields true k e z))=extractRun p V u old e ans := by
  apply Foundations.SigmaParsedWitness.accepted_run <;> assumption

end Foundations.SigmaParsedWitness
