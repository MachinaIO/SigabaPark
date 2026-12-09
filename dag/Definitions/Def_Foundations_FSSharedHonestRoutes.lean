import Definitions.Def_Foundations_FSSharedProofPort
import Definitions.Def_Foundations_Cascade_PacketChain

/-! Wires between the adaptive driver's state/request convention and the common
hash/proof packet. An admitted statement is marked with one leading bit. -/
namespace Foundations.FSSharedHonestRoutes
open SigabaNeo Cslib ROM SigabaNeo.Tape.Prog GGMHM GlueP
open Yao.PrepWriter Cascade.PacketRoute Cascade.PacketChain ShamirRoot

def expandExpr (N : ℕ) :=
  let f := field N
  cat (f 1) (tuple [f 2])
noncomputable def expand (N : ℕ) := route N [1,2] (expandExpr N)
theorem expand_run (N : ℕ) (raw st : ROM.Word) (fit : (encodeTuple [raw,st]).length≤N) :
    (expand N).M.run (encodeTuple [raw,st])=PMF.pure (raw++encodeTuple [st]) := by
  rw [expand,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  have bound (z : ROM.Word) (mem : z∈[raw,st]) := (field_len _ _ mem).trans fit
  have h_raw := bound raw (by simp)
  have h_st := bound st (by simp)
  simp [expandExpr,value_tuple,cat,framed,lit,field,slice,env,port,ld,updApp,
    List.take_of_length_le h_raw,List.take_of_length_le h_st,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

def addressArgsExpr (N : ℕ) :=
  let f := field N
  tuple [cat (framed (f 1)) (f 3),f 2]
noncomputable def addressArgs (N : ℕ) := route N [1,2,3] (addressArgsExpr N)
theorem addressArgs_run (N : ℕ) (a v st : ROM.Word) (fit : (encodeTuple [a,v,st]).length≤N) :
    (addressArgs N).M.run (encodeTuple [a,v,st])=PMF.pure (encodeTuple [Turing.MultiTapeTM.frame a++st,v]) := by
  rw [addressArgs,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  have bound (z : ROM.Word) (mem : z∈[a,v,st]) := (field_len _ _ mem).trans fit
  have h_a := bound a (by simp)
  have h_v := bound v (by simp)
  have h_st := bound st (by simp)
  simp [addressArgsExpr,value_tuple,cat,framed,lit,field,slice,env,port,ld,updApp,
    List.take_of_length_le h_a,List.take_of_length_le h_v,List.take_of_length_le h_st,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

def responseArgsExpr (N : ℕ) :=
  let f := field N
  tuple [tuple [f 1,f 5],tuple [f 2,f 3,f 4]]
noncomputable def responseArgs (N : ℕ) := route N [1,2,3,4,5] (responseArgsExpr N)
theorem responseArgs_run (N : ℕ) (c t l k v : ROM.Word) (fit : (encodeTuple [c,t,l,k,v]).length≤N) :
    (responseArgs N).M.run (encodeTuple [c,t,l,k,v])=PMF.pure (encodeTuple [encodeTuple [c,v],encodeTuple [t,l,k]]) := by
  rw [responseArgs,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  have bound (z : ROM.Word) (mem : z∈[c,t,l,k,v]) := (field_len _ _ mem).trans fit
  have h_c := bound c (by simp)
  have h_t := bound t (by simp)
  have h_l := bound l (by simp)
  have h_k := bound k (by simp)
  have h_v := bound v (by simp)
  simp [responseArgsExpr,value_tuple,cat,framed,lit,field,slice,env,port,ld,updApp,
    List.take_of_length_le h_c,List.take_of_length_le h_t,List.take_of_length_le h_l,List.take_of_length_le h_k,List.take_of_length_le h_v,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

end Foundations.FSSharedHonestRoutes
