import Definitions.Def_Foundations_FSSharedProofPort
import Definitions.Def_Foundations_Cascade_PacketChain

/-! Wires between the adaptive driver's state/request convention and the common
hash/proof packet. An admitted statement is marked with one leading bit. -/
namespace Foundations.FSSharedRoutes
open SigabaNeo Cslib ROM SigabaNeo.Tape.Prog GGMHM GlueP
open Yao.PrepWriter Cascade.PacketRoute Cascade.PacketChain ShamirRoot

def state (s : ROM.State) := encodeTuple [FSCacheTape.wire s.table, encodeTuple s.schemeLog, encodeTuple s.publicLog]
theorem flat (x : ROM.Word) (s : ROM.State) : FSLoggedHashPort.packet x s=Turing.MultiTapeTM.frame x++state s := rfl
def exchangeExpr (N : ℕ) :=
  let f := field N
  tuple [f 2,f 1]
noncomputable def exchange (N : ℕ) := route N [1,2] (exchangeExpr N)
theorem exchange_run (N : ℕ) (st q : ROM.Word) (fit : (encodeTuple [st,q]).length≤N) :
    (exchange N).M.run (encodeTuple [st,q])=PMF.pure (encodeTuple [q,st]) := by
  rw [exchange,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  have bound (z : ROM.Word) (mem : z∈[st,q]) := (field_len _ _ mem).trans fit
  have h_st := bound st (by simp)
  have h_q := bound q (by simp)
  simp [exchangeExpr,value_tuple,cat,framed,lit,field,slice,env,port,ld,updApp,
    List.take_of_length_le h_st,List.take_of_length_le h_q,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

def hashArgExpr (N : ℕ) :=
  let f := field N
  cat (framed (f 2)) (f 1)
noncomputable def hashArg (N : ℕ) := route N [1,2] (hashArgExpr N)
theorem hashArg_run (N : ℕ) (st q : ROM.Word) (fit : (encodeTuple [st,q]).length≤N) :
    (hashArg N).M.run (encodeTuple [st,q])=PMF.pure (Turing.MultiTapeTM.frame q++st) := by
  rw [hashArg,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  have bound (z : ROM.Word) (mem : z∈[st,q]) := (field_len _ _ mem).trans fit
  have h_st := bound st (by simp)
  have h_q := bound q (by simp)
  simp [hashArgExpr,value_tuple,cat,framed,lit,field,slice,env,port,ld,updApp,
    List.take_of_length_le h_st,List.take_of_length_le h_q,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

def wrapOutExpr (N : ℕ) :=
  let f := field N
  tuple [f 1,tuple [f 2,f 3,f 4]]
noncomputable def wrapOut (N : ℕ) := route N [1,2,3,4] (wrapOutExpr N)
theorem wrapOut_run (N : ℕ) (a t l k : ROM.Word) (fit : (encodeTuple [a,t,l,k]).length≤N) :
    (wrapOut N).M.run (encodeTuple [a,t,l,k])=PMF.pure (encodeTuple [a,encodeTuple [t,l,k]]) := by
  rw [wrapOut,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  have bound (z : ROM.Word) (mem : z∈[a,t,l,k]) := (field_len _ _ mem).trans fit
  have h_a := bound a (by simp)
  have h_t := bound t (by simp)
  have h_l := bound l (by simp)
  have h_k := bound k (by simp)
  simp [wrapOutExpr,value_tuple,cat,framed,lit,field,slice,env,port,ld,updApp,
    List.take_of_length_le h_a,List.take_of_length_le h_t,List.take_of_length_le h_l,List.take_of_length_le h_k,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

def admitArgsExpr (pw : ROM.Word) (N : ℕ) :=
  let f := field N
  tuple [tuple [lit [],f 2],cat (tuple [tuple [lit pw,slice 1 1 N],slice 1 1 N]) (f 2),f 1]
noncomputable def admitArgs (pw : ROM.Word) (N : ℕ) := route N [1,2] (admitArgsExpr pw N)
theorem admitArgs_run (pw : ROM.Word) (N : ℕ) (a st : ROM.Word) (fit : (encodeTuple [a,st]).length≤N) :
    (admitArgs pw N).M.run (encodeTuple [a,st])=PMF.pure (encodeTuple [encodeTuple [[],st],encodeTuple [encodeTuple [pw,a.drop 1],a.drop 1]++st,a]) := by
  rw [admitArgs,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  have bound (z : ROM.Word) (mem : z∈[a,st]) := (field_len _ _ mem).trans fit
  have h_a := bound a (by simp)
  have h_st := bound st (by simp)
  simp [admitArgsExpr,value_tuple,cat,framed,lit,field,slice,env,port,ld,updApp,
    List.take_of_length_le h_a,List.take_of_length_le h_st,List.take_of_length_le (show a.tail.length≤N by simp;omega),encodeTuple_cons,encodeTuple_nil,List.append_assoc]

end Foundations.FSSharedRoutes
