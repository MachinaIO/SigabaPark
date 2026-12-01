import Definitions.Def_Foundations_ThresholdVESSBoardProof
import Definitions.Def_Foundations_ThresholdGSSetupCost

/-! A shared scalar sampler and modular double-power queue for an entire
common-challenge transcript. The affine forms in the challenge and private
coins may be reused in arbitrarily many commitment coordinates. The result
retains all sampled response words with the simulated commitments. -/
set_option maxRecDepth 8192
namespace Foundations.ThresholdVESSSimBatch
open SigabaNeo Cslib SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot
open ThresholdElGamalFull ThresholdGSFlatVector PrimeShamirTapeSchemes PrimeShamirWords
open ThresholdVESSBoardTape (flat field)
variable {q n m k P : ℕ} [Fact q.Prime] [NeZero P]

def widths (w b n m : ℕ) := [b*m,w*n,w*n]
def job (P w b : ℕ) (pos neg : Fin n → Fin m) (i : Fin n) := tuple [.literal (toBits w P),
  ThresholdVESSBoardTape.read w (i.val*w) 2,ThresholdVESSBoardTape.read w (i.val*w) 1,
  ThresholdVESSBoardTape.read b ((pos i).val*b) 0,ThresholdVESSBoardTape.read b ((neg i).val*b) 0]
def queue (P w b : ℕ) (pos neg : Fin n → Fin m) := tuple (List.ofFn (job P w b pos neg))
noncomputable def batch (w b n : ℕ) := GenericThresholdSig.MapTape.applyAll (worker w b).M
  (GGMHM.idM (n*(2*w+1))) (room w b n) n
noncomputable def finish (P w b : ℕ) (pos neg : Fin n → Fin m) := save (widths w b n m)
  (queue P w b pos neg) ⟨batch w b n,(batch w b n).cost,le_rfl⟩
noncomputable def tape (P w b t : ℕ) (fs : Fin m → Form q k) (pos neg : Fin n → Fin m) :=
  (Carry.onFirst (sharing b t fs) (bytes [b,w*n,w*n])).andThenLin (finish P w b pos neg).M
def bases (w : ℕ) (u : Fin n → (ZMod P)ˣ) := flat (fun i => ThresholdRSAUnitTape.word w (u i))
@[simp] theorem bases_length (w : ℕ) (u : Fin n → (ZMod P)ˣ) : (bases w u).length=w*n := by
  simp [bases,flat,List.length_flatten,List.map_ofFn,Function.comp_def,ThresholdRSAUnitTape.word,Nat.mul_comm]
def record (w b : ℕ) (pos neg : Fin n → Fin m) (u v : Fin n → (ZMod P)ˣ) (y : Fin m → ZMod q) :=
  encodeTuple [encodeTuple (List.ofFn fun i => ThresholdRSAUnitTape.word w (power (u i) (y (pos i))*power (v i) (y (neg i)))),
    pack b y,bases w u,bases w v]

theorem finish_run (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : q≤2^b) (pos neg : Fin n → Fin m)
    (u v : Fin n → (ZMod P)ˣ) (y : Fin m → ZMod q) :
    (finish P w b pos neg).M.run (encodeTuple [pack b y,bases w u,bases w v])=PMF.pure (record w b pos neg u v y) := by
  let ws := [pack b y,bases w u,bases w v]
  let arg := fun i => encodeTuple (words w b (v i) (u i) (y (pos i)) (y (neg i)))
  let out := fun i => ThresholdRSAUnitTape.word w (power (u i) (y (pos i))*power (v i) (y (neg i)))
  have lens : ws.map List.length=widths w b n m := by simp [ws,widths]
  have select (a : Fin n → (ZMod P)ˣ) (i : Fin n) :
      ((bases w a).drop (i.val*w)).take w=ThresholdRSAUnitTape.word w (a i) :=
    field _ (fun _ => by simp [ThresholdRSAUnitTape.word]) _
  have ev : RSAHashWires.eval id (encodeTuple ws) ws (queue P w b pos neg)=encodeTuple (List.ofFn arg) := by
    simp [queue,job,arg,words,ws,RSAHashWires.eval,ThresholdVESSBoardTape.read,slice,select,List.map_ofFn,Function.comp_def]
  have cap : (encodeTuple (List.ofFn arg)).length≤room w b n := by
    apply GenericThresholdDec.tuple_bound _ _ _ (by simp)
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    rw [enc_len];simp [arg,words,ThresholdRSAUnitTape.word]
  have runs : (List.ofFn arg).map (worker w b).M.run=(List.ofFn out).map PMF.pure := by
    simp only [List.map_ofFn];apply congrArg List.ofFn;funext i;exact worker_run w b hw hn hb (v i) (u i) (y (pos i)) (y (neg i)) 
  have h := GenericThresholdSig.MapTape.applyAll_run (worker w b).M (GGMHM.idM (n*(2*w+1))) (List.ofFn arg) _ cap
  rw [List.length_ofFn,runs,GenericThresholdDec.seq_pure,PMF.pure_bind,GGMHM.run_idM] at h
  · exact save_run _ _ _ ws _ lens (ev ▸ h)
  · apply GenericThresholdDec.tuple_bound _ _ _ (by simp)
    intro z hz;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz;simp [out,ThresholdRSAUnitTape.word]

theorem run (w b t : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (fs : Fin m → Form q k)
    (pos neg : Fin n → Fin m) (u v : Fin n → (ZMod P)ˣ) (c : ZMod q) :
    (tape P w b t fs pos neg).run (encodeTuple [toBits b c.val,bases w u,bases w v])=
      (LinearSigma.draws q t k).map (fun r => record w b pos neg u v (fun j => PrimeShamirWords.eval (fs j) c r)) := by
  let rest := encodeTuple [bases w u,bases w v]
  have cap : (Turing.MultiTapeTM.frame (toBits b c.val)++rest).length≤bytes [b,w*n,w*n] := by
    simp [rest,Turing.MultiTapeTM.length_frame,bytes,GGM.length_encodeTuple'];omega
  change (tape P w b t fs pos neg).run (Turing.MultiTapeTM.frame (toBits b c.val)++rest)=_
  rw [tape,Machine.run_andThenLin,Carry.run_onFirst _ _ _ _ cap,sharing_law hb,PMF.bind_map,PMF.bind_map]
  conv_rhs => rw [←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext r
  exact finish_run w b hw hn (by omega) pos neg u v _

end Foundations.ThresholdVESSSimBatch
