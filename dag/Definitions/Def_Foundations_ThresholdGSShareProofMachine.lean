import Definitions.Def_Foundations_ThresholdGSProofStore
import Definitions.Def_Foundations_SigmaParallel
import Definitions.Def_Foundations_ThresholdGSShareProofRoutes
import Definitions.Def_Foundations_ThresholdGSShareProofSampler

/-! # The GS reducer's physical programmable share-proof operation
The input carries the runtime statement and the full serialized share-proof
oracle state. The output contains the simulated proof, overwritten hash entry
and updated query logs. The same machine handles each decryptor index. -/
set_option maxRecDepth 8192
namespace Foundations.ThresholdGSShareProofMachine
open SigabaNeo Cslib ROM DLog ChaumPedersen SigmaProtocol FiatShamirROMProgramming
open Cascade.PacketChain ThresholdGSShareProofRoutes ThresholdGSProofStore

noncomputable def finish (B : ℕ) := chain (unpackOuter B) (fun b => chain (unpackPair b) ThresholdGSProofStore.stage)

theorem finish_run (B : ℕ) (y t z c : Word) (s : ROM.State)
    (hi : (encodeTuple [encodeTuple [encodeTuple [t,z],c],y,tableWord s.table,encodeTuple s.schemeLog,encodeTuple s.publicLog]).length≤B) :
    (finish B).M.run (encodeTuple [encodeTuple [encodeTuple [t,z],c],y,tableWord s.table,encodeTuple s.schemeLog,encodeTuple s.publicLog]) =
      PMF.pure (packed (result s y (t,z) c)) := by
  unfold finish
  apply pure_chain _ _ _ _ (unpackOuter_run _ _ _ _ _ _ hi)
  intro h
  have ho : encodeTuple [encodeTuple [t,z],c] ++ encodeTuple [y,tableWord s.table,encodeTuple s.schemeLog,encodeTuple s.publicLog] = encodeTuple [encodeTuple [t,z],c,y,tableWord s.table,encodeTuple s.schemeLog,encodeTuple s.publicLog] := by simp [SigabaNeo.Tape.Prog.encodeTuple_cons, SigabaNeo.Tape.Prog.encodeTuple_nil,List.append_assoc]
  rw [ho] at h ⊢
  apply pure_chain _ _ _ _ (unpackPair_run _ _ _ _ _ _ _ h)
  intro hf
  have hp : Turing.MultiTapeTM.frame y ++ (encodeTuple [t,z] ++ encodeTuple [c,tableWord s.table,encodeTuple s.schemeLog,encodeTuple s.publicLog]) = encodeTuple [y,t,z,c,tableWord s.table,encodeTuple s.schemeLog,encodeTuple s.publicLog] := by simp [SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,List.append_assoc]
  rw [hp] at hf ⊢
  exact ThresholdGSProofStore.run _ y t z c s hf

noncomputable def stage (P : ZpParams) (p : SigmaProtocol.Params) (t B n : ℕ) :=
  carry (ThresholdGSShareProofRoutes.head B) (fun _ => SigmaParallel.stage
    (ThresholdGSProofChallengeTape.sampler ((implementation P p t).machine Alg.simulate) n p.chalLen)) finish

def input (pw y : Word) (s : ROM.State) := encodeTuple [pw,y,tableWord s.table,encodeTuple s.schemeLog,encodeTuple s.publicLog]

theorem run (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B n : ℕ) (y : (rel P hv).Y) (s : ROM.State)
    (hw : (SigmaProtocol.paramsWord (rel P hv) p).length≤n) (hy : ((rel P hv).encY y).length≤n)
    (hl : p.chalLen≤n) (hc : 2^p.chalLen≤P.q)
    (hi : (input (SigmaProtocol.paramsWord (rel P hv) p) ((rel P hv).encY y) s).length≤B) :
    ((stage P p t B n).M.run (input (SigmaProtocol.paramsWord (rel P hv) p) ((rel P hv).encY y) s)) =
      (simulated p (implementation P p t) y s ((rel P hv).encY y)).map packed := by
  rw [←ThresholdGSShareProofSampler.post P hv p t y s,PMF.map_comp,←PMF.bind_pure_comp]
  unfold stage input
  apply carry_run _ _ _ _ _ _ (head_run _ _ _ _ _ _ hi) _ _ (fun _ => ThresholdGSShareProofSampler.law P hv p t y n hw hy hl hc)
  intro r _ fit
  exact finish_run _ _ r.1.1 r.1.2 r.2 s fit

noncomputable def proofPort (P : ZpParams) (p : SigmaProtocol.Params) (t B n : ℕ) :=
  chain (request B) (fun bound => stage P p t bound n)

/-- The proof machine implements the step interface used by adaptive proof clients. -/
theorem portLaw (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B n : ℕ) (y : (rel P hv).Y) (s : ROM.State)
    (hw : (SigmaProtocol.paramsWord (rel P hv) p).length≤n) (hy : ((rel P hv).encY y).length≤n)
    (hl : p.chalLen≤n) (hc : 2^p.chalLen≤P.q)
    (hi : (encodeTuple [SigmaProtocol.paramsWord (rel P hv) p,stateWord s,(rel P hv).encY y]).length≤B) :
    ROMProofQueryGame.Simulator.step (proofPort P p t B n).M (SigmaProtocol.paramsWord (rel P hv) p) ((rel P hv).encY y) (stateWord s) =
      (simulated p (implementation P p t) y s ((rel P hv).encY y)).map (fun r => (r.1,stateWord r.2)) := by
  have h := request_run _ _ _ _ hi
  have h' : (proofPort P p t B n).M.run _ = _ := pure_chain _ _ _ _ h (fun fit => run P hv p t _ n y s hw hy hl hc fit)
  unfold ROMProofQueryGame.Simulator.step
  rw [h',PMF.map_comp]
  apply congrArg (fun f => PMF.map f _)
  funext r
  simp only [Function.comp_apply,packed]
  rw [show decodeArgs 2 (encodeTuple [r.1,stateWord r.2])=_ from CPACipher.decodeArgs_encodeTuple [r.1,stateWord r.2]]

end Foundations.ThresholdGSShareProofMachine
