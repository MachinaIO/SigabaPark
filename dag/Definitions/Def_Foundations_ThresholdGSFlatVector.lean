import Definitions.Def_Foundations_ThresholdGSVectorGame
import Definitions.Def_Foundations_ThresholdSigningJobs

/-! A flat tape machine for GS share vectors. All interpolation dot products
run in one field matrix scan. A fixed-width router constructs a queue of
modular double-exponentiation jobs, consumed by one reused worker machine. -/
namespace Foundations.ThresholdGSFlatVector
open SigabaNeo Cslib SigabaNeo.Lattices.Algo Cslib.Crypto.Protocols.SecretSharing
open ThresholdElGamalFull RSAHashWires RSAHashStages ShamirRoot ThresholdGSResponsePort
open PrimeShamirTapeSchemes PrimeShamirTape PrimeShamirWords
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]

noncomputable def rows (b : ℕ) (c : Fin N → Fin m → ZMod q) :=
  List.ofFn (fun i => row (n:=b*m) (chunks b m (c i)))
noncomputable def dots (b : ℕ) (c : Fin N → Fin m → ZMod q) : Stage :=
  ⟨sampler b (b*m) 0 (rows b c),1000000000000000000*(b*m+work b (b*m) N 0+10)^3,
    by simpa [rows] using PrimeShamirTape.cost b (b*m) 0 (rows b c)⟩

theorem dot_run (b : ℕ) (hb : 2*q≤2^b) (c : Fin N → Fin m → ZMod q) (y : Fin m → ZMod q) :
    (dots b c).M.run (pack b y)=PMF.pure (pack b (fun i => ∑ j,c i j*y j)) := by
  have h := PrimeShamirTape.law hb (rows b c) (pack b y) 0 (by simp)
  simp only [pack_length,BitString.uniformList_zero,PMF.pure_map,List.append_nil] at h
  rw [dots,h]
  apply congrArg PMF.pure
  simp only [rows,value,List.map_ofFn,Function.comp_def,pack]
  congr 1
  apply congrArg List.ofFn
  funext i
  change toBits b (BitString.SubsetSum.hash (row (n:=b*m) (chunks b m (c i))) (fun i => (pack b y)[i.val]?.getD false)).val=_
  rw [row_score _ _ _ (chunks_length ..) (pack_length b y),chunks_score _ _ _ _ (pack_length b y),unpack_pack (by omega)]

theorem slice (b : ℕ) (y : Fin N → ZMod q) (i : Fin N) :
    ((pack b y).drop (i.val*b)).take b=toBits b (y i).val := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [show pack b y=toBits b (y 0).val++pack b (fun j => y j.succ) by simp [pack,List.ofFn_succ]]
    induction i using Fin.cases with
    | zero => simp
    | succ j =>
      have e : (toBits b (y 0).val).drop (j.val*b+b)=[] := List.drop_eq_nil_iff.mpr (by simp)
      simpa [Nat.succ_mul,List.drop_append,e] using ih (fun k => y k.succ) j

def firstPow (w : ℕ) := tuple [.reg 0,.literal (toBits w 1),.reg 2,.reg 3]
def secondPow := tuple [.reg 1,.reg 0,.reg 2,.reg 5]
noncomputable def worker (w b : ℕ) : Stage :=
  ShamirRoot.seq (save [w,w,w,b,b] (firstPow w) (ThresholdRSAAuxPort.rsa w b))
    (ShamirRoot.seq (route [w,w,w,w,b,b] secondPow) (ThresholdRSAAuxPort.rsa w b))
def words (w b : ℕ) (v u : (ZMod P)ˣ) (a d : ZMod q) :=
  [toBits w P,ThresholdRSAUnitTape.word w v,ThresholdRSAUnitTape.word w u,toBits b a.val,toBits b d.val]

theorem worker_run (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : q≤2^b)
    (v u : (ZMod P)ˣ) (a d : ZMod q) : (worker w b).M.run (encodeTuple (words w b v u a d))=
      PMF.pure (ThresholdRSAUnitTape.word w (power u a*power v d)) := by
  let ws := words w b v u a d
  let W := ThresholdRSAUnitTape.word (n:=P) w
  have h := raised w b hw hn hb (1:(ZMod P)ˣ) u a
  simp only [Units.val_one,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn,one_mul] at h
  have hl : ws.map List.length=[w,w,w,b,b] := by simp [ws,words,ThresholdRSAUnitTape.word]
  have h' : (ThresholdRSAAuxPort.rsa w b).M.run (RSAHashWires.eval id (encodeTuple ws) ws (firstPow w))=
      PMF.pure (W (power u a)) := by simpa [ws,words,firstPow,RSAHashWires.eval,AccumulatorPower.input,ThresholdRSAUnitTape.word,W] using h
  have run := save_run _ _ _ _ _ hl h'
  have hl' : (W (power u a)::ws).map List.length=[w,w,w,w,b,b] := by simp [W,ThresholdRSAUnitTape.word,hl]
  have r := route_run _ secondPow _ hl'
  change (worker w b).M.run (encodeTuple ws)=_
  rw [worker,followed _ _ _ _ run,followed _ _ _ _ r]
  exact raised w b hw hn hb (power u a) v d

variable (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)
noncomputable def weights := fun i j => coef p L num i j
noncomputable def task (b : ℕ) (i : Fin N) :=
  tuple [.reg 1,.reg 2,.reg 3,.literal (toBits b (wt p L i none).val),.take b (.drop (i.val*b) (.reg 0))]
noncomputable def queue (b : ℕ) := tuple ((List.finRange N).map (task p L b))
def room (w b N : ℕ) := N*(2*bytes [w,w,w,b,b]+1)
noncomputable def prepare (w b : ℕ) := ShamirRoot.seq
  (save (widths w b m) (.reg 3) (dots b (weights p L num)))
  (route (b*N::widths w b m) (queue p L b))
noncomputable def machine (w b : ℕ) := (prepare p L num w b).M.andThenLin
  (GenericThresholdSig.MapTape.applyAll (worker w b).M (GGMHM.idM (N*(2*w+1))) (room w b N) N)

theorem law (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (v u : (ZMod P)ˣ) (hv : v^q=1)
    (ys : L → ZMod q) : (machine p L num w b).run (input L num w b v u ys)=PMF.pure
      (encodeTuple ((List.finRange N).map fun i => ThresholdRSAUnitTape.word w (publicShares p L v u ys i))) := by
  let y := ys ∘ num
  let d := fun i => dot p L num i ys
  let ws := [toBits w P,ThresholdRSAUnitTape.word w v,ThresholdRSAUnitTape.word w u,pack b y]
  let js := (List.finRange N).map (fun i => encodeTuple (words w b v u (wt p L i none) (d i)))
  let zs := (List.finRange N).map fun i => ThresholdRSAUnitTape.word w (publicShares p L v u ys i)
  have lens : ws.map List.length=widths w b m := by simp [ws,widths,ThresholdRSAUnitTape.word]
  have dr := dot_run b hb (weights p L num) y
  have sr := save_run _ (.reg 3) _ ws (pack b d) lens dr
  have more : (pack b d::ws).map List.length=b*N::widths w b m := by simp [lens]
  have qr := route_run _ (queue p L b) _ more
  have jobs : RSAHashWires.eval id (encodeTuple (pack b d::ws)) (pack b d::ws) (queue p L b)=encodeTuple js := by
    simp [queue,js,task,words,RSAHashWires.eval,ws,slice,List.map_map,Function.comp_def]
  rw [jobs] at qr
  have hjs : js.length=N := by simp [js]
  have hlim : (encodeTuple js).length≤room w b N := by
    apply GenericThresholdDec.tuple_bound _ _ _ hjs.le
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rw [enc_len];simp [words,ThresholdRSAUnitTape.word]
  have runs : js.map (worker w b).M.run=zs.map PMF.pure := by
    simp only [js,zs,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro i _
    rw [worker_run w b hw hn (by omega),formula p L num i v u hv]
  have out : (encodeTuple zs).length≤N*(2*w+1) := by
    apply GenericThresholdDec.tuple_bound _ _ _ (by simp [zs])
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    simp [ThresholdRSAUnitTape.word]
  change (machine p L num w b).run (encodeTuple ws)=_
  have batch := GenericThresholdSig.MapTape.applyAll_run (worker w b).M (GGMHM.idM (N*(2*w+1))) js _ hlim
  rw [hjs,runs,GenericThresholdDec.seq_pure,PMF.pure_bind] at batch
  rw [machine,Machine.run_andThenLin,prepare,followed _ _ _ _ sr,qr,PMF.pure_bind,batch]
  exact GGMHM.run_idM _ _ out

end Foundations.ThresholdGSFlatVector
