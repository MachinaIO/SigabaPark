import Definitions.Def_Foundations_FSProgrammedOutputTape

/-! Packet preparation for the honest, single-query Fiat–Shamir prover.
The routes retain the private commitment state across the hash query. -/
namespace Foundations.FSProverRoutes
open SigabaNeo SigabaNeo.Tape.Prog Cslib GlueP GGMHM ROM Yao.PrepWriter Cascade.PacketRoute

def beginCommitExpr (N : ℕ) :=
  let f := field N
  tuple [tuple [f 1,f 2,f 3],f 1,f 2,f 3]
noncomputable def beginCommit (N : ℕ) := route N [1,2,3] (beginCommitExpr N)
theorem beginCommit_law (N : ℕ) (p x y : ROM.Word) (h : (encodeTuple [p,x,y]).length≤N) :
    (beginCommit N).M.run (encodeTuple [p,x,y])=PMF.pure (encodeTuple [encodeTuple [p,x,y],p,x,y]) := by
  have hp : p.length≤N := (field_len [p,x,y] _ (by simp)).trans h
  have hx : x.length≤N := (field_len [p,x,y] _ (by simp)).trans h
  have hy : y.length≤N := (field_len [p,x,y] _ (by simp)).trans h
  rw [beginCommit,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  simp [beginCommitExpr,value_tuple,field,slice,cat,lit,framed,env,port,ld,updApp,List.take_of_length_le,hp,hx,hy,encodeTuple_cons,encodeTuple_nil]
theorem beginCommit_cost (N : ℕ) : (beginCommit N).M.cost≤KM*(10000*(N+1))^2 := by
  apply (beginCommit N).cost.trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [beginCommit,route,beginCommitExpr,field,slice,cat,lit,framed,tuple];omega

def commitFlatExpr (N : ℕ) :=
  let f := field N
  cat (f 1) (tuple [f 2,f 3,f 4])
noncomputable def commitFlat (N : ℕ) := route N [1,2,3,4] (commitFlatExpr N)
theorem commitFlat_law (N : ℕ) (raw p x y : ROM.Word) (h : (encodeTuple [raw,p,x,y]).length≤N) :
    (commitFlat N).M.run (encodeTuple [raw,p,x,y])=PMF.pure (raw++encodeTuple [p,x,y]) := by
  have hraw : raw.length≤N := (field_len [raw,p,x,y] _ (by simp)).trans h
  have hp : p.length≤N := (field_len [raw,p,x,y] _ (by simp)).trans h
  have hx : x.length≤N := (field_len [raw,p,x,y] _ (by simp)).trans h
  have hy : y.length≤N := (field_len [raw,p,x,y] _ (by simp)).trans h
  rw [commitFlat,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  simp [commitFlatExpr,value_tuple,field,slice,cat,lit,framed,env,port,ld,updApp,List.take_of_length_le,hraw,hp,hx,hy,encodeTuple_cons,encodeTuple_nil]
theorem commitFlat_cost (N : ℕ) : (commitFlat N).M.cost≤KM*(10000*(N+1))^2 := by
  apply (commitFlat N).cost.trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [commitFlat,route,commitFlatExpr,field,slice,cat,lit,framed,tuple];omega

def addressExpr (N : ℕ) :=
  let f := field N
  tuple [tuple [f 5,f 1],tuple [f 3,f 4,f 5,f 2,f 1]]
noncomputable def address (N : ℕ) := route N [1,2,3,4,5] (addressExpr N)
theorem address_law (N : ℕ) (t st p x y : ROM.Word) (h : (encodeTuple [t,st,p,x,y]).length≤N) :
    (address N).M.run (encodeTuple [t,st,p,x,y])=PMF.pure (encodeTuple [encodeTuple [y,t],encodeTuple [p,x,y,st,t]]) := by
  have ht : t.length≤N := (field_len [t,st,p,x,y] _ (by simp)).trans h
  have hst : st.length≤N := (field_len [t,st,p,x,y] _ (by simp)).trans h
  have hp : p.length≤N := (field_len [t,st,p,x,y] _ (by simp)).trans h
  have hx : x.length≤N := (field_len [t,st,p,x,y] _ (by simp)).trans h
  have hy : y.length≤N := (field_len [t,st,p,x,y] _ (by simp)).trans h
  rw [address,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  simp [addressExpr,value_tuple,field,slice,cat,lit,framed,env,port,ld,updApp,List.take_of_length_le,ht,hst,hp,hx,hy,encodeTuple_cons,encodeTuple_nil]
theorem address_cost (N : ℕ) : (address N).M.cost≤KM*(10000*(N+1))^2 := by
  apply (address N).cost.trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [address,route,addressExpr,field,slice,cat,lit,framed,tuple];omega

def resumeFlatExpr (N : ℕ) :=
  let f := field N
  cat (framed (f 1)) (f 2)
noncomputable def resumeFlat (N : ℕ) := route N [1,2] (resumeFlatExpr N)
theorem resumeFlat_law (N : ℕ) (c saved : ROM.Word) (h : (encodeTuple [c,saved]).length≤N) :
    (resumeFlat N).M.run (encodeTuple [c,saved])=PMF.pure (Turing.MultiTapeTM.frame c++saved) := by
  have hc : c.length≤N := (field_len [c,saved] _ (by simp)).trans h
  have hsaved : saved.length≤N := (field_len [c,saved] _ (by simp)).trans h
  rw [resumeFlat,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  simp [resumeFlatExpr,value_tuple,field,slice,cat,lit,framed,env,port,ld,updApp,List.take_of_length_le,hc,hsaved,encodeTuple_cons,encodeTuple_nil]
theorem resumeFlat_cost (N : ℕ) : (resumeFlat N).M.cost≤KM*(10000*(N+1))^2 := by
  apply (resumeFlat N).cost.trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [resumeFlat,route,resumeFlatExpr,field,slice,cat,lit,framed,tuple];omega

def beginResponseExpr (N : ℕ) :=
  let f := field N
  tuple [tuple [f 2,f 3,f 4,f 5,f 1],f 6]
noncomputable def beginResponse (N : ℕ) := route N [1,2,3,4,5,6] (beginResponseExpr N)
theorem beginResponse_law (N : ℕ) (c p x y st t : ROM.Word) (h : (encodeTuple [c,p,x,y,st,t]).length≤N) :
    (beginResponse N).M.run (encodeTuple [c,p,x,y,st,t])=PMF.pure (encodeTuple [encodeTuple [p,x,y,st,c],t]) := by
  have hc : c.length≤N := (field_len [c,p,x,y,st,t] _ (by simp)).trans h
  have hp : p.length≤N := (field_len [c,p,x,y,st,t] _ (by simp)).trans h
  have hx : x.length≤N := (field_len [c,p,x,y,st,t] _ (by simp)).trans h
  have hy : y.length≤N := (field_len [c,p,x,y,st,t] _ (by simp)).trans h
  have hst : st.length≤N := (field_len [c,p,x,y,st,t] _ (by simp)).trans h
  have ht : t.length≤N := (field_len [c,p,x,y,st,t] _ (by simp)).trans h
  rw [beginResponse,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  simp [beginResponseExpr,value_tuple,field,slice,cat,lit,framed,env,port,ld,updApp,List.take_of_length_le,hc,hp,hx,hy,hst,ht,encodeTuple_cons,encodeTuple_nil]
theorem beginResponse_cost (N : ℕ) : (beginResponse N).M.cost≤KM*(10000*(N+1))^2 := by
  apply (beginResponse N).cost.trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [beginResponse,route,beginResponseExpr,field,slice,cat,lit,framed,tuple];omega

def checkResponseExpr (N : ℕ) :=
  let f := field N
  tuple [cat (framed (lit [])) (f 1),f 2]
noncomputable def checkResponse (N : ℕ) := route N [1,2] (checkResponseExpr N)
theorem checkResponse_law (N : ℕ) (raw t : ROM.Word) (h : (encodeTuple [raw,t]).length≤N) :
    (checkResponse N).M.run (encodeTuple [raw,t])=PMF.pure (encodeTuple [Turing.MultiTapeTM.frame []++raw,t]) := by
  have hraw : raw.length≤N := (field_len [raw,t] _ (by simp)).trans h
  have ht : t.length≤N := (field_len [raw,t] _ (by simp)).trans h
  rw [checkResponse,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  simp [checkResponseExpr,value_tuple,field,slice,cat,lit,framed,env,port,ld,updApp,List.take_of_length_le,hraw,ht,encodeTuple_cons,encodeTuple_nil]
theorem checkResponse_cost (N : ℕ) : (checkResponse N).M.cost≤KM*(10000*(N+1))^2 := by
  apply (checkResponse N).cost.trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [checkResponse,route,checkResponseExpr,field,slice,cat,lit,framed,tuple];omega

def responseFlatExpr (N : ℕ) :=
  let f := field N
  cat (f 1) (tuple [f 2])
noncomputable def responseFlat (N : ℕ) := route N [1,2] (responseFlatExpr N)
theorem responseFlat_law (N : ℕ) (raw t : ROM.Word) (h : (encodeTuple [raw,t]).length≤N) :
    (responseFlat N).M.run (encodeTuple [raw,t])=PMF.pure (raw++encodeTuple [t]) := by
  have hraw : raw.length≤N := (field_len [raw,t] _ (by simp)).trans h
  have ht : t.length≤N := (field_len [raw,t] _ (by simp)).trans h
  rw [responseFlat,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  simp [responseFlatExpr,value_tuple,field,slice,cat,lit,framed,env,port,ld,updApp,List.take_of_length_le,hraw,ht,encodeTuple_cons,encodeTuple_nil]
theorem responseFlat_cost (N : ℕ) : (responseFlat N).M.cost≤KM*(10000*(N+1))^2 := by
  apply (responseFlat N).cost.trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [responseFlat,route,responseFlatExpr,field,slice,cat,lit,framed,tuple];omega

def finishExpr (N : ℕ) :=
  let f := field N
  tuple [f 3,f 2]
noncomputable def finish (N : ℕ) := route N [1,2,3] (finishExpr N)
theorem finish_law (N : ℕ) (a z t : ROM.Word) (h : (encodeTuple [a,z,t]).length≤N) :
    (finish N).M.run (encodeTuple [a,z,t])=PMF.pure (encodeTuple [t,z]) := by
  have ha : a.length≤N := (field_len [a,z,t] _ (by simp)).trans h
  have hz : z.length≤N := (field_len [a,z,t] _ (by simp)).trans h
  have ht : t.length≤N := (field_len [a,z,t] _ (by simp)).trans h
  rw [finish,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  simp [finishExpr,value_tuple,field,slice,cat,lit,framed,env,port,ld,updApp,List.take_of_length_le,ha,hz,ht,encodeTuple_cons,encodeTuple_nil]
theorem finish_cost (N : ℕ) : (finish N).M.cost≤KM*(10000*(N+1))^2 := by
  apply (finish N).cost.trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [finish,route,finishExpr,field,slice,cat,lit,framed,tuple];omega

end Foundations.FSProverRoutes
