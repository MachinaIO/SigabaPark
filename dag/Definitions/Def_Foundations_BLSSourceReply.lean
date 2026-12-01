import Definitions.Def_Foundations_BLSRecognizedLookup
import Definitions.Def_Foundations_BLSAggregateUnmask

/-! # Closed source-group reply stage for BLS hash and signing ports -/
namespace Foundations.BLSSourceReply
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing BLSGroupROM
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter

def fields (P : Certified.Params) (mark : Bool) (r a b : ℕ) :=
  [[mark],toBits (BLSEntryMachine.widthOf P.val.q) r,P.val.g1 a,P.val.g1 b]

def request (P : Certified.Params) (hash : Bool) (B : ℕ) :=
  let base := if hash then lit (P.val.g1 1) else field B 3
  let acc := if hash then test 1 0 (field B 4) (lit (P.val.g1 0)) else lit (P.val.g1 0)
  let flag := if hash then lit [true] else test 1 0 (lit []) (lit [true])
  tuple [tuple [field B 2,base,acc],flag]

def argument (P : Certified.Params) (hash mark : Bool) (r a b : ℕ) :=
  encodeTuple [toBits (BLSEntryMachine.widthOf P.val.q) r,P.val.g1 (if hash then 1 else a),
    P.val.g1 (if hash && mark then b else 0)]

def keep (hash mark : Bool) := if hash || !mark then [true] else []

noncomputable def stage (P : Certified.Params) (hash : Bool) (N : ℕ) :=
  carry (route N [1,2,3,4] (request P hash N))
    (fun _ => CurveScalar.machine P.val.curve P.val.q.log2)
    (fun B => route B [1,2] (blank 2 (lit []) (field B 1)))

theorem args (P : Certified.Params) (hash mark : Bool) (r a b N : ℕ)
    (hn : (encodeTuple (fields P mark r a b)).length≤N) :
    (route N [1,2,3,4] (request P hash N)).M.run (encodeTuple (fields P mark r a b)) =
      PMF.pure (encodeTuple [argument P hash mark r a b, keep hash mark]) := by
  rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl hn]
  have h (v : Word) (hv : v ∈ fields P mark r a b) := (field_len _ _ hv).trans hn
  have r' := h (toBits (BLSEntryMachine.widthOf P.val.q) r) (by simp [fields])
  have a' := h (P.val.g1 a) (by simp [fields])
  have b' := h (P.val.g1 b) (by simp [fields])
  cases hash <;> cases mark <;>
    simp (config:={decide:=true}) [request,argument,fields,keep,value_tuple,test,field,slice,lit,env,port,
      GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le r',List.take_of_length_le a',List.take_of_length_le b']

theorem linear (P : Certified.Params) (hash mark : Bool) (r : Scalar P) (a b : ℕ) :
    (CurveScalar.machine P.val.curve P.val.q.log2).M.run (argument P hash mark r.val a b) =
      PMF.pure (P.val.g1 ((if hash && mark then b else 0)+r.val*(if hash then 1 else a))) := by
  have h := BLSAggregateUnmask.linear P r.val (if hash then 1 else a) (if hash && mark then b else 0)
    (r.isLt.trans Nat.lt_log2_self)
  have dec (n : ℕ) : BLSExtraction.readPoint P (P.val.g1 n) = BLSArithmetic.point P n :=
    BLSExtraction.read_encoded P _ (BLSArithmetic.point_reduced P n)
  have enc (n : ℕ) : P.val.curve.encPoint (BLSArithmetic.point P n) = P.val.g1 n := rfl
  simpa only [enc,BLSAggregateUnmask.registers,dec,CurveRound.registers,argument,BLSEntryMachine.widthOf]
    using h

theorem law (P : Certified.Params) (hash mark : Bool) (a b r : Scalar P) (N : ℕ)
    (hn : (encodeTuple (fields P mark r.val a.val b.val)).length≤N) :
    (stage P hash N).M.run (encodeTuple (fields P mark r.val a.val b.val)) =
      PMF.pure (if hash then BLSSimulation.hashWord P (BLSArithmetic.point P b.val) mark r
        else if mark then [] else P.val.curve.encPoint (P.val.curve.smul r.val (BLSArithmetic.point P a.val))) := by
  let z := P.val.g1 ((if hash && mark then b.val else 0)+r.val*(if hash then 1 else a.val))
  unfold stage
  apply pure_carry _ _ _ _ _ z _ (args P hash mark r.val a.val b.val N hn) (fun _ => linear P hash mark r a.val b.val)
  intro hf
  rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl hf]
  have hz := (field_len _ z (by simp)).trans hf
  have clean : (blank 2 (lit []) (field (first (route N [1,2,3,4] (request P hash N)).bound (CurveScalar.machine P.val.curve P.val.q.log2)).bound 1)).value (env (GlueP.ld [1,2] [z,keep hash mark])) =
      (if keep hash mark=[] then [] else z) := by
    by_cases h : keep hash mark=[] <;> simp (config:={decide:=true}) [blank,field,slice,lit,env,port,
      GlueP.ld,GlueP.updApp,Function.update_apply,h,List.take_of_length_le hz]
  rw [clean]
  apply congrArg PMF.pure
  cases hash <;> cases mark <;>
    simp [keep,z,BLSSimulation.hashWord_eq,exponent,BLSArithmetic.scalar_point] <;> try rfl
  apply (CurveOrder.encoded_eq P.val.curve (BLSArithmetic.valid P) _ _).mpr
  simp [Fin.val_add,Nat.add_comm,Params.q]

end Foundations.BLSSourceReply
