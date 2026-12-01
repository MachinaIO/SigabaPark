import Definitions.Def_Foundations_SigmaParsedWitnessEvent

namespace Foundations.SigmaParsedWitness
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed SigmaReplayRecord
theorem accepted_run {R : Relation} (p : Params) (V : Interface) (br : Branch R p V)
    (u : Context R) (old e ans : Word) (ht : u.t.length=V.commit) (hz : u.z.length=V.response)
    (ho : IsChal p old) (he : IsChal p e) (ne : old≠e) (good : eligible p V u e ans=true) :
    let k := SigmaReplayWitness.transcriptPrefix V (R:=R) u.y u.t
    let z := slot u.B u.j.val V.response ans
    (SigmaReplayExtractTape.machine k.length p.chalLen V.response (2*V.witness+1) (V.impl.machine Alg.extract)).run
      (encodeTuple (fields true k old u.z++fields true k e z))=extractRun p V u old e ans := by
  intro k z
  have leng := good
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at leng
  have hv : z.length=V.response := leng.2.1
  rw [extractRun,if_pos ⟨ne,good⟩]
  apply SigmaReplayWitness.decoded (E:=V.impl.machine Alg.extract) k old u.z e z k.length p.chalLen V.response V.witness
    (extract (R:=R) p V.impl u.y u.t old u.z e z) rfl ho he hz hv ne
  · exact br.recoverSize u.y u.t old u.z e z ht ho hz he hv
  · have eq : req k old u.z e z=encodeTuple [V.header,R.encY u.y,u.t,old,u.z,e,z] :=
      (GGMHM.encodeTuple_append' [V.header,R.encY u.y,u.t] [old,u.z,e,z]).symm
    rw [eq]
    exact br.recover u.y u.t old u.z e z ht ho hz he hv
end Foundations.SigmaParsedWitness
