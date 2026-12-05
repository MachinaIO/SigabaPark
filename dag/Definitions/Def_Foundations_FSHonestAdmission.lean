import Definitions.Def_Foundations_FSSharedProofPort
import Definitions.Def_Foundations_Cascade_PacketChain

/-! Wires between the adaptive driver's state/request convention and the common
hash/proof packet. An admitted statement is marked with one leading bit. -/
namespace Foundations.FSHonestAdmission
open SigabaNeo Cslib ROM SigabaNeo.Tape.Prog GGMHM GlueP
open Yao.PrepWriter Cascade.PacketRoute Cascade.PacketChain ShamirRoot

def repeatReqExpr (N : ℕ) :=
  let f := field N
  tuple [f 2,f 2,f 1]
noncomputable def repeatReq (N : ℕ) := route N [1,2] (repeatReqExpr N)
theorem repeatReq_run (N : ℕ) (st q : ROM.Word) (fit : (encodeTuple [st,q]).length≤N) :
    (repeatReq N).M.run (encodeTuple [st,q])=PMF.pure (encodeTuple [q,q,st]) := by
  rw [repeatReq,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  have bound (z : ROM.Word) (mem : z∈[st,q]) := (field_len _ _ mem).trans fit
  have h_st := bound st (by simp)
  have h_q := bound q (by simp)
  simp [repeatReqExpr,value_tuple,cat,framed,lit,field,slice,env,port,ld,updApp,
    List.take_of_length_le h_st,List.take_of_length_le h_q,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

def realArgsExpr (pw : ROM.Word) (N : ℕ) :=
  let f := field N
  tuple [tuple [lit [],f 3],tuple [cat (framed (lit pw)) (f 2),f 3],f 1]
noncomputable def realArgs (pw : ROM.Word) (N : ℕ) := route N [1,2,3] (realArgsExpr pw N)
theorem realArgs_run (pw : ROM.Word) (N : ℕ) (flag q st : ROM.Word) (fit : (encodeTuple [flag,q,st]).length≤N) :
    (realArgs pw N).M.run (encodeTuple [flag,q,st])=PMF.pure (encodeTuple [encodeTuple [[],st],encodeTuple [Turing.MultiTapeTM.frame pw++q,st],flag]) := by
  rw [realArgs,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  have bound (z : ROM.Word) (mem : z∈[flag,q,st]) := (field_len _ _ mem).trans fit
  have h_flag := bound flag (by simp)
  have h_q := bound q (by simp)
  have h_st := bound st (by simp)
  simp [realArgsExpr,value_tuple,cat,framed,lit,field,slice,env,port,ld,updApp,
    List.take_of_length_le h_flag,List.take_of_length_le h_q,List.take_of_length_le h_st,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

end Foundations.FSHonestAdmission
