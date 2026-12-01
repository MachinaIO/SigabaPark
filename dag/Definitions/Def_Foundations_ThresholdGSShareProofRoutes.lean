import Definitions.Def_Foundations_FSProgrammedOutputTape
import Definitions.Def_Foundations_Cascade_PacketChain

/-! # Routing the GS share-proof machine's runtime statement and private table -/
namespace Foundations.ThresholdGSShareProofRoutes
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP
open Cascade.PacketRoute Yao.PrepWriter

def headW (B : ℕ) := let f := field B; tuple [tuple [f 1,f 2],f 2,f 3,f 4,f 5]
noncomputable def head (B : ℕ) := route B [1,2,3,4,5] (headW B)
theorem head_run (B : ℕ) (pw y tbl sl pl : List Bool)
    (h : (encodeTuple [pw,y,tbl,sl,pl]).length≤B) :
    (head B).M.run (encodeTuple [pw,y,tbl,sl,pl])=PMF.pure (encodeTuple [encodeTuple [pw,y],y,tbl,sl,pl]) := by
  rw [head,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (v) (hv : v∈[pw,y,tbl,sl,pl]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [headW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l pw (by simp)),List.take_of_length_le (l y (by simp)),List.take_of_length_le (l tbl (by simp)),List.take_of_length_le (l sl (by simp)),List.take_of_length_le (l pl (by simp))]

def unpackOuterW (B : ℕ) := let f := field B; cat (f 1) (tuple [f 2,f 3,f 4,f 5])
noncomputable def unpackOuter (B : ℕ) := route B [1,2,3,4,5] (unpackOuterW B)
theorem unpackOuter_run (B : ℕ) (raw y tbl sl pl : List Bool)
    (h : (encodeTuple [raw,y,tbl,sl,pl]).length≤B) :
    (unpackOuter B).M.run (encodeTuple [raw,y,tbl,sl,pl])=PMF.pure (raw ++ encodeTuple [y,tbl,sl,pl]) := by
  rw [unpackOuter,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (v) (hv : v∈[raw,y,tbl,sl,pl]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [unpackOuterW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l raw (by simp)),List.take_of_length_le (l y (by simp)),List.take_of_length_le (l tbl (by simp)),List.take_of_length_le (l sl (by simp)),List.take_of_length_le (l pl (by simp))]

def unpackPairW (B : ℕ) := let f := field B; cat (framed (f 3)) (cat (f 1) (tuple [f 2,f 4,f 5,f 6]))
noncomputable def unpackPair (B : ℕ) := route B [1,2,3,4,5,6] (unpackPairW B)
theorem unpackPair_run (B : ℕ) (tz c y tbl sl pl : List Bool)
    (h : (encodeTuple [tz,c,y,tbl,sl,pl]).length≤B) :
    (unpackPair B).M.run (encodeTuple [tz,c,y,tbl,sl,pl])=PMF.pure (MultiTapeTM.frame y ++ (tz ++ encodeTuple [c,tbl,sl,pl])) := by
  rw [unpackPair,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (v) (hv : v∈[tz,c,y,tbl,sl,pl]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [unpackPairW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l tz (by simp)),List.take_of_length_le (l c (by simp)),List.take_of_length_le (l y (by simp)),List.take_of_length_le (l tbl (by simp)),List.take_of_length_le (l sl (by simp)),List.take_of_length_le (l pl (by simp))]

def requestW (B : ℕ) := let f := field B; cat (framed (f 1)) (cat (framed (f 3)) (f 2))
noncomputable def request (B : ℕ) := route B [1,2,3] (requestW B)
theorem request_run (B : ℕ) (pw st y : List Bool) (h : (encodeTuple [pw,st,y]).length≤B) :
    (request B).M.run (encodeTuple [pw,st,y]) = PMF.pure (MultiTapeTM.frame pw ++ (MultiTapeTM.frame y ++ st)) := by
  rw [request,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (v) (hv : v∈[pw,st,y]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [requestW,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l pw (by simp)),List.take_of_length_le (l st (by simp)),List.take_of_length_le (l y (by simp))]

end Foundations.ThresholdGSShareProofRoutes
