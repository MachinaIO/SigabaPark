import Definitions.Def_Foundations_HORSTVerifyMachine
import Definitions.Def_Foundations_GeneralLamportMask
import Definitions.Def_Foundations_Impl_RSAHashStages
import Definitions.Def_Foundations_RevocationTreeBatch

/-! # A tape signer for HORST with individual authentication paths
The secret-key tape supplies the tree hash key and the preimage array. The
message encoder returns its selection bitmap. The signer computes each path
on the native ADS implementation, attaches the matching preimage, and selects
the requested openings. Shared siblings may appear in several openings. -/
namespace Foundations.HORSTManyPaths
open SigabaNeo Cslib MerkleTree RSAHashWires RSAHashStages
open SigabaNeo.Tape.Prog (encodeTuple_cons encodeTuple_nil)
abbrev W := List Bool
def n (q : Params) := 2^q.depth
def proofLen (q : Params) := q.depth*(2*q.digestLen+1)
def openingLen (q : Params) := 2*q.itemLen+2*proofLen q+2
def rows (N offset : ℕ) := (List.range N).map fun j => Expr.reg (offset+j)
theorem eval_rows (x : W) (pre data tail : List W) :
    (rows data.length pre.length).map (eval id x (pre++data++tail))=data := by
  apply List.ext_getElem (by simp [rows])
  intro i hi hj
  simp [rows,eval,List.getElem?_append,show ¬pre.length+i<pre.length by omega,hj]

def call (pw : W) (N j : ℕ) := tuple [.literal pw,.reg 1,.literal (unary (j+1)),.reg (2+j),tuple (rows N 2)]
def calls (pw : W) (key : W) (data : List W) :=
  (List.range data.length).map fun j => encodeTuple [pw,key,unary (j+1),data.getD j [],encodeTuple data]
def before (q : Params) (b : ℕ) := tuple
  (((List.range (n q)).map (call (ADS.paramsWord (adsParams q b)) (n q)))++[.reg 0]++rows (n q) 2)
def pair (N j : ℕ) := tuple [.reg (1+j),.reg (1+N+j)]
def after (N : ℕ) := tuple [.reg 0,tuple ((List.range N).map (pair N))]
def openings (xs ps : List W) := (xs.zip ps).map fun z => encodeTuple [z.1,z.2]

theorem before_law (q : Params) (b : ℕ) (bits key : W) (xs : List W) (hl : xs.length=n q) :
    let ws:=bits::key::xs
    eval id (encodeTuple ws) ws (before q b)=encodeTuple (calls (ADS.paramsWord (adsParams q b)) key xs ++ bits::xs) := by
  dsimp only
  have rowsLaw:=eval_rows (encodeTuple (bits::key::xs)) [bits,key] xs []
  simp only [List.length_cons,List.length_nil,List.append_nil,List.cons_append,List.nil_append,hl] at rowsLaw
  simp [before,calls,eval_tuple,List.map_append,List.map_map,Function.comp_def,call,rowsLaw,eval,hl,List.getD,show ∀ j,2+j=j+1+1 by omega]
  
theorem after_law (bits : W) (xs ps : List W) (hl : ps.length=xs.length) :
    let ws:=bits::(xs++ps)
    eval id (encodeTuple ws) ws (after xs.length)=encodeTuple [bits,encodeTuple (openings xs ps)] := by
  dsimp only;simp only [after,eval_tuple,List.map_cons,List.map_nil,eval,List.getElem?_cons_zero,Option.getD_some]
  congr 2
  simp only [List.cons.injEq,and_true]
  apply congrArg encodeTuple
  apply List.ext_getElem (by simp [openings,hl])
  intro i hi hj
  have lt : i<xs.length := by simpa using hi
  have idx : xs.length+(i+1)=(xs.length+i)+1 := by omega
  simp [pair,eval,openings,List.getElem?_append,lt,show ¬xs.length+i<xs.length by omega,
    show i<ps.length by omega,Nat.add_assoc,show ∀ j,1+j=j+1 by omega]
  simp only [idx,List.getElem_cons_succ];simp [List.getElem_append_right]

noncomputable def prover (q : Params) (k b : ℕ) (H : Impl CRHash.sig) :=
  RevocationTree.Call.single ((MTU.implementation q k b H).machine ADS.Alg.prove)
def ks (q : Params) (K : ℕ) := n q::K::List.replicate (n q) q.itemLen
def outKs (q : Params) := n q::(List.replicate (n q) q.itemLen ++ List.replicate (n q) (proofLen q))
def argCap (q : Params) (b K : ℕ) :=
  2*((ADS.paramsWord (adsParams q b)).length+K+n q+q.itemLen+n q*(2*q.itemLen+1))+5
noncomputable def core (q : Params) (k b K : ℕ) (H : Impl CRHash.sig) :=
  let M:=prover q k b H
  let Q:=(route (outKs q) (after (n q))).M.andThenLin (GeneralLamport.Native.selector (openingLen q) (n q))
  (route (ks q K) (before q b)).M.andThenLin
    (RevocationTree.Batch.machine M Q (M.time+argCap q b K) (n q) (1+n q))
def inCap (q : Params) (K m : ℕ) := 2*(m+K+n q*(2*q.itemLen+1))+2
noncomputable def signer (q : Params) (k b K m : ℕ) (H : Impl CRHash.sig) (E : Machine) :=
  (Carry.onFirst E (inCap q K m)).andThenLin (core q k b K H)

theorem batch_pure (M : Machine) (xs ys : List W)
    (h : List.Forall₂ (fun x y => M.run x=PMF.pure y) xs ys) :
    RevocationTree.Batch.allCalls M xs=PMF.pure ys := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [RevocationTree.Batch.allCalls,h,ih,PMF.pure_map]

theorem field_lengths (xs : List W) (k : ℕ) (h : ∀ z∈xs,z.length=k) :
    xs.map List.length=List.replicate xs.length k := by
  apply List.ext_getElem (by simp);intro i hi hj;simp [h _ (List.getElem_mem ..)]

theorem signing (q : Params) (k b K V : ℕ) (ht : 0<q.digestLen) (H : Impl CRHash.sig)
    (f : W → W → W) (hf : CompressesBy q k H f) (wd : CRHash.WellDefined (hParams q k) H)
    (key : W) (hk : key∈(CRHash.setup (hParams q k) H).support) (keyLen : key.length=K)
    (xs : List W) (dataset : ADS.IsDataSet (adsParams q b) xs)
    (m bits : W) (E : Machine) (enc : E.run m=PMF.pure bits) (ml : m.length≤V) (bl : bits.length=n q) :
    let ps := (List.range xs.length).map fun j => encodeTuple (MerkleTree.path (f key) q.depth xs j)
    (signer q k b K V H E).run (encodeTuple (m::key::xs))=
      PMF.pure (encodeTuple [encodeTuple (GeneralLamport.Native.select bits (openings xs ps))]) := by
  let pw:=ADS.paramsWord (adsParams q b)
  let ps:=(List.range xs.length).map fun j => encodeTuple (MerkleTree.path (f key) q.depth xs j)
  have xl : xs.length=n q := dataset.1
  have xw : ∀ z∈xs,z.length=q.itemLen := dataset.2
  have xlw:=Glue.length_encodeTuple_eq xs q.itemLen xw
  have psn : ps.length=xs.length := by simp [ps]
  have hashlen:=MTQ.length_f_of_wd q k H f hf wd key hk
  have psw : ∀ z∈ps,z.length=proofLen q := by
    intro z hz;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hz
    rw [Glue.length_encodeTuple_eq _ q.digestLen (length_mem_path (f key) q.itemLen q.digestLen hashlen _ xs _ dataset.1 xw),length_path];rfl
  have one:=((MTU.isMT_implementation q k b ht H f hf wd).2.2.1 key hk xs dataset).2
  have runCalls : RevocationTree.Batch.allCalls (prover q k b H) (calls pw key xs)=PMF.pure ps := by
    apply batch_pure
    apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    apply List.forall₂_same.mpr
    intro j hj;have jlt := List.mem_range.mp hj
    have h:=one (j+1) (by omega) (by unfold n at xl;omega)
    simpa [prover,RevocationTree.Call.single_run,ADS.prove,Glue.out1_eq_map (MTU.implementation q k b H) ADS.Alg.prove rfl,pw] using h
  let M:=prover q k b H
  let Q:=(route (outKs q) (after (n q))).M.andThenLin (GeneralLamport.Native.selector (openingLen q) (n q))
  have bound : ∀ z∈calls pw key xs++bits::xs,z.length≤M.time+argCap q b K := by
    intro z hz;rcases List.mem_append.mp hz with h|h
    · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp h;have lt:=List.mem_range.mp hj
      have ww : (xs.getD j []).length=q.itemLen := by simpa [List.getD,lt] using xw xs[j] (List.getElem_mem ..)
      simp [pw,argCap,encodeTuple_cons,encodeTuple_nil,ww,keyLen,bl,unary,xlw,xl] at *;omega
    · rcases List.mem_cons.mp h with rfl|hh
      · simp [argCap,bl];omega
      · simp [argCap,xw _ hh];omega
  have bat:=RevocationTree.Batch.run_machine M Q (M.time+argCap q b K) (calls pw key xs) (bits::xs)
    (Nat.le_add_right ..) bound
  have nc : (calls pw key xs).length=n q := by simp [calls,xl]
  simp only [nc,List.length_cons,xl] at bat
  rw [Nat.add_comm (n q) 1] at bat
  change (_ : PMF W)=PMF.pure (encodeTuple [encodeTuple (GeneralLamport.Native.select bits (openings xs ps))])
  rw [signer,Machine.run_andThenLin,encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simp [inCap,encodeTuple_cons,keyLen,xlw,xl];omega),
    enc,PMF.pure_map,←encodeTuple_cons,PMF.pure_bind,core,Machine.run_andThenLin,
    route_run _ _ _ (by simp [ks,bl,keyLen,field_lengths xs _ xw,xl]),before_law _ _ _ _ _ xl,PMF.pure_bind]
  change (RevocationTree.Batch.machine M Q _ _ _).run (encodeTuple (calls pw key xs++bits::xs))=_
  rw [bat,runCalls,PMF.pure_bind]
  simp only [Q,Machine.run_andThenLin,List.cons_append]
  rw [route_run _ _ _ (by simp [outKs,bl,List.map_append,field_lengths xs _ xw,field_lengths ps _ psw,psn,xl]),
    ←xl,after_law _ _ _ psn,PMF.pure_bind]
  apply GeneralLamport.Native.selector_run _ _ _ _ (by simpa [xl] using bl) (by simp [openings,psn])
  intro z hz;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hz
  simp [openingLen,encodeTuple_cons,encodeTuple_nil,xw _ (List.of_mem_zip hp).1,psw _ (List.of_mem_zip hp).2];omega
end Foundations.HORSTManyPaths
