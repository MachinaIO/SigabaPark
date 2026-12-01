import Definitions.Def_Foundations_BLSSourceReply
import Definitions.Def_Foundations_BLSLookupCost

/-! # BLS online reply machine with a persistent shared table
The invocation packet contains challenge points, a raw query and the old
dictionary. The machine returns the group reply and updated dictionary. -/
namespace Foundations.BLSTableReply
open SigabaNeo SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog Cslib Pairing BLSGroupROM ShamirRoot
open Cascade.PacketRoute Cascade.PacketChain Cascade.RedLookup Yao.PrepWriter GGM GGMHM
open BLSRecognizedLookup BLSRecognition

def request (q u v : Word) (s : VTable) := encodeTuple [packet q s,u,v]
def assemble (B : ℕ) := tuple [tuple [field B 1,field B 2,field B 4,field B 5],field B 3]

theorem assemble_run (B : ℕ) (m r tab u v : Word) (h : (encodeTuple [m,r,tab,u,v]).length≤B) :
    (route B [1,2,3,4,5] (assemble B)).M.run (encodeTuple [m,r,tab,u,v]) =
      PMF.pure (encodeTuple [encodeTuple [m,r,u,v],tab]) := by
  rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have bound (x : Word) (hx : x∈[m,r,tab,u,v]) := (field_len _ _ hx).trans h
  simp (config:={decide:=true}) [assemble,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le (bound m (by simp)),List.take_of_length_le (bound r (by simp)),
    List.take_of_length_le (bound u (by simp)),List.take_of_length_le (bound v (by simp)),List.take_of_length_le (bound tab (by simp))]

noncomputable def finish (P : Certified.Params) (hash : Bool) (B : ℕ) :=
  chain (BLSPrivateLookup.unpack B) fun C =>
    chain (route C [1,2,3,4,5] (assemble C)) fun D => first D (BLSSourceReply.stage P hash D)

noncomputable def stage (P : Certified.Params) (hash : Bool) (Q t L N B : ℕ) :=
  chain (first B (lookup P Q t L N)) (finish P hash)

def reply (P : Certified.Params) (hash : Bool) (a b : Scalar P) (e : Entry P) :=
  if hash then BLSSimulation.hashWord P (BLSArithmetic.point P b.val) e.1 e.2
  else if e.1 then [] else P.val.curve.encPoint (P.val.curve.smul e.2.val (BLSArithmetic.point P a.val))

theorem finish_run (P : Certified.Params) (hash : Bool) (B : ℕ) (e : Entry P) (a b : Scalar P) (s : VTable)
    (h : (encodeTuple [BLSCacheMachine.output s (BLSPrivateLookup.wire P e),P.val.g1 a.val,P.val.g1 b.val]).length≤B) :
    (finish P hash B).M.run (encodeTuple [BLSCacheMachine.output s (BLSPrivateLookup.wire P e),P.val.g1 a.val,P.val.g1 b.val]) =
      PMF.pure (encodeTuple [reply P hash a b e,tableWord s]) := by
  let u := P.val.g1 a.val
  let v := P.val.g1 b.val
  let z := BLSPrivateLookup.wire P e
  let f := BLSSourceReply.fields P e.1 e.2.val a.val b.val
  have un := BLSPrivateLookup.unpack_run _ _ _ _ h
  have join : BLSCacheMachine.output s z ++ encodeTuple [u,v] =
      encodeTuple [[z.1],z.2,tableWord s,u,v] := by simp [BLSCacheMachine.output,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  change _ = PMF.pure (BLSCacheMachine.output s z ++ encodeTuple [u,v]) at un
  rw [join] at un
  unfold finish
  apply pure_chain _ _ _ _ un
  intro h₁
  apply pure_chain _ _ _ _ (assemble_run _ _ _ _ _ _ h₁)
  intro h₂
  rw [first_run _ _ _ _ h₂]
  have h₃ := (field_len _ (encodeTuple f) (by exact List.mem_cons_self)).trans h₂
  rw [show encodeTuple [[z.1],z.2,u,v] = encodeTuple f from rfl,
    BLSSourceReply.law P hash e.1 a b e.2 _ h₃,PMF.pure_map]
  rfl

theorem run {I : Type} [DecidableEq I] (P : Certified.Params) (code : I ↪ Word) (hash : Bool)
    (Q t L N B : ℕ) (i : I) (st : List (I × Entry P)) (a b : Scalar P)
    (hi : (code i).length≤L) (hn : st.length≤N) (hist : ∀ x∈st,(code x.1).length≤L)
    (h : (request (code i) (P.val.g1 a.val) (P.val.g1 b.val) (BLSCacheMachine.repr code (BLSPrivateLookup.wire P) st)).length≤B) :
    (stage P hash Q t L N B).M.run (request (code i) (P.val.g1 a.val) (P.val.g1 b.val)
      (BLSCacheMachine.repr code (BLSPrivateLookup.wire P) st)) =
      (memoize (fun _ : I => BLSBoundedReduction.entries P Q t) i st).map fun (e,s) =>
        encodeTuple [reply P hash a b e, tableWord (BLSCacheMachine.repr code (BLSPrivateLookup.wire P) s)] := by
  let encodeState := BLSCacheMachine.repr code (BLSPrivateLookup.wire P)
  let u := P.val.g1 a.val
  let v := P.val.g1 b.val
  let sample := memoize (fun _ : I => BLSBoundedReduction.entries P Q t) i st
  let mid := fun x : Entry P × List (I × Entry P) =>
    encodeTuple [BLSCacheMachine.output (encodeState x.2) (BLSPrivateLookup.wire P x.1),u,v]
  have left : (first B (lookup P Q t L N)).M.run (request (code i) u v (encodeState st)) = sample.map mid := by
    rw [request,first_run _ _ _ _ h,memoized P code Q t L N i st hi hn hist,PMF.map_comp]
    rfl
  unfold stage
  rw [←PMF.bind_pure_comp]
  apply map_chain _ _ _ _ mid left
  exact fun x _ hx => finish_run P hash _ x.1 a b (encodeState x.2) hx

end Foundations.BLSTableReply
