import Definitions.Def_Foundations_ThresholdGSBoundedHash

/-! # Native two-port programmable simulator for threshold GS share proofs
Both machines operate on the same serialized table and query logs. The lookup
accepts arbitrary query words within its clock, including out-of-domain words. -/
namespace Foundations.ThresholdGSNativeSimulator
open SigabaNeo Cslib ROM DLog ChaumPedersen SigmaProtocol FiatShamirROMProgramming
open ThresholdGSProofStore ROMProofQueryGame

noncomputable def simulator (P : ZpParams) (p : SigmaProtocol.Params) (t B m n : ℕ) :
    Simulator where
  proof := (ThresholdGSShareProofMachine.proofPort P p t B n).M
  oracle := (ThresholdGSBoundedHash.stage ⟨FiatShamirROMChaumPedersen.capacity P,p.chalLen⟩ B m n).M
  initial := stateWord empty

theorem proof (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B m n : ℕ)
    (y : (rel P hv).Y) (s : ROM.State) (hw : (SigmaProtocol.paramsWord (rel P hv) p).length≤n)
    (hy : ((rel P hv).encY y).length≤n) (hl : p.chalLen≤n) (hc : 2^p.chalLen≤P.q)
    (hi : (encodeTuple [SigmaProtocol.paramsWord (rel P hv) p,stateWord s,(rel P hv).encY y]).length≤B) :
    Simulator.step (simulator P p t B m n).proof (SigmaProtocol.paramsWord (rel P hv) p) ((rel P hv).encY y) (stateWord s) =
      (simulated p (implementation P p t) y s ((rel P hv).encY y)).map (fun r => (r.1,stateWord r.2)) :=
  ThresholdGSShareProofMachine.portLaw P hv p t B n y s hw hy hl hc hi

theorem oracle (P : ZpParams) (p : SigmaProtocol.Params) (t B m n : ℕ) (pw x : Word) (s : ROM.State)
    (hm : s.table.length≤m) (hl : p.chalLen≤n) (hx : x.length≤n) (ht : (tableWord s.table).length≤n)
    (hi : (encodeTuple [pw,stateWord s,x]).length≤B) :
    Simulator.step (simulator P p t B m n).oracle pw x (stateWord s) =
      (ROM.hash ⟨FiatShamirROMChaumPedersen.capacity P,p.chalLen⟩ true x s).map (fun r => (r.1,stateWord r.2)) := by
  unfold Simulator.step
  rw [show (simulator P p t B m n).oracle.run _ = _ from ThresholdGSBoundedHash.run _ _ _ _ pw x s hm hl hx ht hi,PMF.map_comp]
  apply congrArg (fun f => PMF.map f _)
  funext r
  simp only [Function.comp_apply,packed]
  rw [show decodeArgs 2 (encodeTuple [r.1,stateWord r.2])=_ from CPACipher.decodeArgs_encodeTuple [r.1,stateWord r.2]]

end Foundations.ThresholdGSNativeSimulator
