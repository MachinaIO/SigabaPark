import Definitions.Def_Foundations_IDNativeOutput
import Definitions.Def_Foundations_IDHonestReply

/-! # Native verifier calls with an unrestricted private state
One execution of the first verifier supplies both the public challenge and the
private register. The second verifier consumes the same register verbatim.
Malformed native output uses the identification interface's decoding rule. -/
namespace Foundations.IDPrivateVerifier
open SigabaNeo Cslib IDHostCircuit MerkleBounds
noncomputable def both : Wire IDNativeOutput.raw :=
  tupleW [IDNativeOutput.out true 0, IDNativeOutput.out true 1]
noncomputable def start (M : Machine) := M.andThenLin (both.gate M.time).M
noncomputable def finish (M : Machine) := IDNativeOutput.machine M false 0
def record (v : W × W) := encodeTuple [v.1,v.2]
theorem sampled (M : Machine) (x : W) : (start M).run x=(M.run x).map (fun w =>
    let l := decodeTuple 2 w
    record (l.getD 0 [],l.getD 1 [])) := by
  rw [start,Machine.run_andThenLin,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have fit := MLoop.length_le_time_of_mem_run M x w hw
  let u : IDNativeOutput.raw.D M.time := ⟨w,fit⟩
  apply (both.run M.time u).trans
  apply congrArg PMF.pure
  rw [both,tuple_value]
  simp only [List.map_cons,List.map_nil]
  rw [IDNativeOutput.value true 0 M.time w fit,IDNativeOutput.value true 1 M.time w fit]
  rfl
theorem opening (p : ID.Params) (I : Impl ID.sig) (vk t : W) :
    (start (I.machine ID.Alg.verify1)).run (encodeTuple [ID.paramsWord p,vk,t])=
      (ID.verify1 p I vk t).map record := by
  rw [sampled,ID.verify1,out2,Impl.run,PMF.map_comp,PMF.map_comp];rfl
theorem closing (p : ID.Params) (I : Impl ID.sig) (vk vst z : W) :
    (finish (I.machine ID.Alg.verify2)).run (encodeTuple [ID.paramsWord p,vk,vst,z])=ID.verify2 p I vk vst z := by
  rw [finish,IDNativeOutput.execution,ID.verify2,out1,Impl.run,PMF.map_comp];rfl
theorem uniform : ∃ K d : ℕ,∀ M : Machine,(start M).cost+(finish M).cost≤K*(M.cost+1)^d := by
  let z := fun M : Machine => M.cost
  have c : Poly z Machine.cost := linear (by intro M;unfold z;omega)
  have t : Poly z Machine.time := c.of_le (fun M => Nat.le_add_right ..)
  obtain ⟨H,e,F⟩ := both.cost
  have b := ((const H).mul ((t.add (const 1)).pow e)).of_le (fun M => (both.gate M.time).cost.trans (F M.time))
  have s : Poly z (fun M => (start M).cost) := (((const 500000).mul c).mul b).of_le (fun M => Machine.cost_andThenLin_le_mul ..)
  exact s.add (IDNativeOutput.uniform false 0)
end Foundations.IDPrivateVerifier
