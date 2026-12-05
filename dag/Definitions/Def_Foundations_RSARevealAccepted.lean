import Definitions.Def_Foundations_RSARevealRuntime
import Definitions.Def_Foundations_RSARevealImageTape
import Definitions.Def_Foundations_HORSTManyPaths

/-! # Interactive RSA reveal driver on accepted blinding rows
The modulus, challenge, and accepted blinders are input fields. For each slot
the driver computes the modular public image, assembles the masked replies,
and runs the adaptive client with that computed public vector. -/
namespace Foundations.RSARevealAccepted
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashWires RSAHashStages
abbrev W := List Bool

def flags (marks : List Bool) := (List.range marks.length).zip marks
def prepare (w : ℕ) (marks : List Bool) := tuple
  (((flags marks).map fun (i,m) => tuple [.reg 0,.reg (2+i),if m then .reg 1 else .literal (toBits w 1)])++
    ((flags marks).map fun (i,m) => if m then .literal [] else .cat (.literal [true]) (.reg (2+i))))
def inputs (w n y : ℕ) (zs : List ℕ) := toBits w n :: toBits w y :: zs.map (toBits w)
def asks (w n y : ℕ) (zs : List ℕ) (ms : List Bool) := (flags ms).map fun (i,m) =>
  RSARevealImageTape.input w n (zs.getD i 0) (if m then y else 1)
def replies (w : ℕ) (zs : List ℕ) (ms : List Bool) := (flags ms).map fun (i,m) =>
  if m then [] else true::toBits w (zs.getD i 0)
def image (w e n y : ℕ) (zs : List ℕ) (im : ℕ × Bool) :=
  toBits w ((if im.2 then y else 1)*(zs.getD im.1 0)^e%n)
def widths (w : ℕ) (ms : List Bool) := ms.map fun m => if m then 0 else w+1

theorem index {ms : List Bool} {im : ℕ × Bool} (h : im∈flags ms) : im.1 < ms.length :=
  List.mem_range.mp (List.of_mem_zip h).1

theorem preLaw (w n y : ℕ) (zs : List ℕ) (ms : List Bool) (len : zs.length=ms.length) :
    (route (w::w::List.replicate ms.length w) (prepare w ms)).M.run (encodeTuple (inputs w n y zs)) =
      PMF.pure (encodeTuple (asks w n y zs ms++replies w zs ms)) := by
  have maplen : (zs.map (toBits w)).map List.length=List.replicate ms.length w := by
    rw [←len];apply List.ext_getElem <;> simp
  rw [route_run _ _ _ (by simp [inputs,maplen])]
  simp only [prepare,eval_tuple,List.map_append,List.map_map,asks,replies]
  congr 2
  apply congrArg₂ List.append <;> apply List.map_congr_left <;> rintro ⟨i,m⟩ him <;>
    have hi : i<zs.length := by simpa [len] using index him
  all_goals cases m <;> simp [Function.comp_def,inputs,eval_tuple,eval,RSARevealImageTape.input,List.getD,
    show 2+i=i+1+1 by omega,List.getElem?_eq_getElem hi,List.getElem?_map]

def finishExpr (w d : ℕ) := tuple ((tuple ((HORSTManyPaths.rows d d).map (.payload w))) ::
  HORSTManyPaths.rows d 0)
def P (w d : ℕ) := d*(2*w+1)
def S (w d : ℕ) := 2*P w d+1+d*(2*(w+1)+1)
noncomputable def finish (A : Machine 1) (w : ℕ) (ms : List Bool) :=
  (route (widths w ms++List.replicate ms.length (2*w+1)) (finishExpr w ms.length)).M.andThenLin
    (RSARevealRuntime.machine A (P w ms.length) (S w ms.length) ms.length)

theorem replyWidth (w : ℕ) (zs : List ℕ) (ms : List Bool) :
    (replies w zs ms).map List.length=widths w ms := by
  apply List.ext_getElem (by simp [replies,widths,flags])
  intro i hi hj
  have h : i < ms.length := by simpa [widths] using hj
  simp [replies,widths,flags,h];split <;> simp

noncomputable def machine (A : Machine 1) (w e : ℕ) (ms : List Bool) :=
  let M:=RSARevealImageTape.machine w e
  (route (w::w::List.replicate ms.length w) (prepare w ms)).M.andThenLin
    (RevocationTree.Batch.machine M (finish A w ms) (M.time+6*w+4) ms.length ms.length)

set_option maxHeartbeats 1000000 in
theorem execution (A : Machine 1) (w e n y : ℕ) (zs : List ℕ) (ms : List Bool)
    (hn : 1<n) (hw : n<2^w) (hy : y<n) (len : zs.length=ms.length) (hz : ∀ z∈zs,z<n) :
    let r:=replies w zs ms
    let pub:=encodeTuple ((flags ms).map (image w e n y zs))
    (machine A w e ms).run (encodeTuple (inputs w n y zs))=
      (A.runWith (fun q (_ : Unit) => PMF.pure (RSARevealRuntime.get q.2 0 r,())) pub ()).map
        (fun z => SigabaNeo.Inline.pairOut z.1 (RSARevealRuntime.state pub r)) := by
  dsimp only
  let M:=RSARevealImageTape.machine w e
  let r:=replies w zs ms
  let is':=(flags ms).map (image w e n y zs)
  let os:=is'.map (fun v => encodeTuple [v])
  have cnt : r.length=ms.length := by simp [r,replies,flags]
  have il : is'.length=ms.length := by simp [is',flags]
  have vl : ∀ v∈is',v.length=w := by
    intro v hv;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hv;exact length_toBits ..
  have rl : ∀ v∈r,v.length≤w+1 := by
    intro v hv;obtain ⟨⟨i,m⟩,_,rfl⟩:=List.mem_map.mp hv;cases m <;> simp
  have ol : os.map List.length=List.replicate ms.length (2*w+1) := by
    rw [←il];apply List.ext_getElem (by simp [os]);intro i hi hj
    simp [os,vl _ (List.getElem_mem ..),SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil]
  have run : RevocationTree.Batch.allCalls M (asks w n y zs ms)=PMF.pure os := by
    apply HORSTManyPaths.batch_pure
    simp only [asks,os,is',List.map_map]
    apply List.forall₂_map_left_iff.mpr;apply List.forall₂_map_right_iff.mpr;apply List.forall₂_same.mpr
    rintro ⟨i,m⟩ hm;have hi : i<zs.length := by simpa [len] using index hm
    exact RSARevealImageTape.compute w e n (zs.getD i 0) _ hn hw
      (by simpa [List.getD,hi] using hz zs[i] (List.getElem_mem ..)) (by cases m <;> simp <;> omega)
  have bat:=RevocationTree.Batch.run_machine M (finish A w ms) (M.time+6*w+4) (asks w n y zs ms) r
    (by omega) (by
      intro z h;rcases List.mem_append.mp h with h|h
      · obtain ⟨⟨i,m⟩,_,rfl⟩:=List.mem_map.mp h
        simp [RSARevealImageTape.input,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil];omega
      · have :=rl z h;omega)
  rw [run,PMF.pure_bind,cnt,show (asks w n y zs ms).length=ms.length by simp [asks,flags]] at bat
  rw [machine,Machine.run_andThenLin,preLaw _ _ _ _ _ len,PMF.pure_bind,bat,finish,Machine.run_andThenLin,
    route_run _ _ _ (by rw [List.map_append,ol,replyWidth]),PMF.pure_bind]
  let x:=encodeTuple (r++os)
  have a:=HORSTManyPaths.eval_rows x r os []
  have b:=HORSTManyPaths.eval_rows x [] r os
  simp only [List.append_nil,cnt,os,List.length_map,il] at a
  simp only [List.nil_append,List.length_nil,cnt] at b
  have payload : ((HORSTManyPaths.rows ms.length ms.length).map (.payload w)).map (eval id x (r++os))=is' := by
    simp only [List.map_map,Function.comp_def,eval]
    change List.map ((RSAHashWires.payload false w) ∘ eval id x (r++os)) _=_
    rw [←List.map_map,a]
    change List.map _ (is'.map _)=_
    rw [List.map_map];conv_rhs => rw [←List.map_id is'] 
    apply List.map_congr_left;intro v hv
    change RSAHashWires.payload false w (encodeTuple [v])=v
    rw [←vl v hv,SigabaNeo.Tape.Prog.encodeTuple_cons,RSAHashWires.payload_frame]
  change (RSARevealRuntime.machine A (P w ms.length) (S w ms.length) ms.length).run (eval id x (r++os) (finishExpr w ms.length))=_
  rw [finishExpr,eval_tuple,List.map_cons,eval_tuple,payload,b]
  have result:=RSARevealRuntime.execution A (P w ms.length) (S w ms.length) (encodeTuple is') r (by
    simpa [P,il] using Glue.length_encodeTuple_le is' w (fun v hv => (vl v hv).le)) (by
    have hp:=Glue.length_encodeTuple_le is' w (fun v hv => (vl v hv).le)
    have hr:=Glue.length_encodeTuple_le r (w+1) rl
    simp only [RSARevealRuntime.state,SigabaNeo.Tape.Prog.encodeTuple_cons,List.length_append,
      SigabaNeo.Tape.Prog.length_frame,S,P] 
    rw [cnt] at hr;rw [il] at hp;omega)
  rw [cnt] at result;exact result
end Foundations.RSARevealAccepted
