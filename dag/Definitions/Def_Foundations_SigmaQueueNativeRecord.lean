import Definitions.Def_Foundations_SigmaQueueWitness
namespace Foundations.SigmaQueueNativeRecord
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed SigmaParsedWitness SigmaReplayRecord
def normalized (B j w : ℕ) (ans : List Bool) := SigmaReplayFixedWidth.norm w (slot B j w ans)
noncomputable def record {R : Relation} (p : Params) (V : Interface) (u : Context R) (old e ans : Word) :=
  let k := SigmaReplayWitness.transcriptPrefix V (R:=R) u.y u.t
  encodeTuple (fields true k old u.z ++ fields (eligible p V u e ans) k e (normalized u.B u.j.val V.response ans))
noncomputable def backend (p : Params) (V : Interface) (k : ℕ) :=
  SigmaReplayExtractTape.machine k p.chalLen V.response (2*V.witness+1) (V.impl.machine Alg.extract)
theorem native {R : Relation} (p : Params) (V : Interface) (br : Branch R p V) (sound : SpecialSound R p V.impl)
    (u : Context R) (old e ans : Word) (ht : u.t.length=V.commit) (ho : IsChal p old) (he : IsChal p e)
    (hz : u.z.length=V.response) (good : Accepting p V.impl u.y u.t old u.z) :
    let k := SigmaReplayWitness.transcriptPrefix V (R:=R) u.y u.t
    (((backend p V k.length).run (record p V u old e ans)).map (fun w => w.headD false))=
      (extractRun p V u old e ans).map (valid (R:=R) u.y) := by
  intro k
  let z := normalized u.B u.j.val V.response ans
  have len : z.length=V.response := SigmaReplayFixedWidth.size .. 
  let E := V.impl.machine Alg.extract
  have actual : E.run (req k old u.z e z)=(extract (R:=R) p V.impl u.y u.t old u.z e z).map SigmaAndABI.one := by
    rw [show req k old u.z e z=encodeTuple [V.header,R.encY u.y,u.t,old,u.z,e,z] from
      (GGMHM.encodeTuple_append' [V.header,R.encY u.y,u.t] [old,u.z,e,z]).symm]
    exact br.recover u.y u.t old u.z e z ht ho hz he len
  have width (x) (hx : x∈(E.run (req k old u.z e z)).support) : x.length=2*V.witness+1 := by
    rw [actual] at hx
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    simp [SigmaAndABI.one,GGM.length_encodeTuple',br.recoverSize u.y u.t old u.z e z ht ho hz he len w hw]
  have law := SigmaReplayExtractTape.run true (eligible p V u e ans) k k old e u.z z k.length p.chalLen V.response
    (2*V.witness+1) E rfl rfl ho he hz len width
  change (PMF.map _ ((SigmaReplayExtractTape.machine _ _ _ _ E).run (encodeTuple (fields true k old u.z ++ fields (eligible p V u e ans) k e z))))=_
  rw [law,SigmaParsedWitness.one p V br sound u old e ans ht ho he hz good]
  by_cases ne : old=e <;> cases a : eligible p V u e ans <;>
    simp [ok,ne,a,PMF.map_comp,Function.comp_def,PMF.map_const,Function.const_def]
end Foundations.SigmaQueueNativeRecord
