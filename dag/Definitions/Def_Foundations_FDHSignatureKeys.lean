import Definitions.Def_Foundations_FDHNativeSignature
import Definitions.Def_Foundations_ReceiverDHReduction
/-! # Full-domain signature keys on the TDP's native game distribution -/
namespace Foundations.FDHSignatureKeys
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ROM FDHRuntimeInit IDHostCircuit MerkleBounds
noncomputable def prep := tupleW [FDHRuntimeInit.paramsWire]
def args (p : Signature.Params) (tp : TDF.Params) : FDHRuntimeInit.Args :=
  ⟨TDF.paramsWord tp,0,(encodeTuple [Signature.paramsWord p]).length⟩
noncomputable def machine (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) :=
  ReceiverDHReduction.machine ((prep.gate (args p tp)).M.andThenLin (t.machine TDF.Alg.keyGen))
theorem run (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (h : ROM.Params)
    (s : State) :
    (machine p tp t).runWith (fun q => ROM.hash h false q.2) (encodeTuple [Signature.paramsWord p]) s =
      ((t.machine TDF.Alg.keyGen).run (encodeTuple [TDF.paramsWord tp])).map (fun z => (z,s)) := by
  let a := args p tp
  let d : FDHRuntimeInit.input.D a := ⟨encodeTuple [Signature.paramsWord p],Nat.le_refl _⟩
  have prepared : (prep.gate a).M.run (encodeTuple [Signature.paramsWord p])=PMF.pure (encodeTuple [TDF.paramsWord tp]) := by
    apply (prep.run a d).trans
    change PMF.pure (prep.value a d)=_
    simp only [prep,tuple_value,List.map_cons,List.map_nil];rfl
  rw [machine,ReceiverDHReduction.machine_law,LamportR.runWith_closed,Machine.run_andThenLin,prepared,PMF.pure_bind]
theorem generated (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (h : ROM.Params)
    (i : ROMSignature.Implementation) (hk : i.machine Signature.Alg.keyGen=machine p tp t) (s : State) :
    ROMSignature.keyGen h p i s=(TDF.keyGen tp t).map (fun z => (z,s)) := by
  unfold ROMSignature.keyGen ROM.Impl.run TDF.keyGen out2 SigabaNeo.Impl.run
  simp only [hk,run,PMF.map_comp]
  change ((PMF.map _ _) : PMF (List Word × State)).bind _=_
  rw [PMF.bind_map,←PMF.bind_pure_comp]
  rfl
end Foundations.FDHSignatureKeys
