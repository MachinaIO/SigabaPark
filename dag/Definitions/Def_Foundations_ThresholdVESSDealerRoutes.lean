import Definitions.Def_Foundations_ThresholdVESSAdvanceTape
import Definitions.Def_Foundations_ThresholdVESSPrivateHash
import Definitions.Def_Foundations_FSIndexTape

/-! Packet routes for honest dealer sampling, private cache lookup, affine
response replay and serialization with the sampled salt. -/
namespace Foundations.ThresholdVESSDealerRoutes
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP
open Cascade.PacketRoute Yao.PrepWriter

def launchW (D : ℕ) (points : Word) := let f := field D; tuple [f 1,f 2,tuple [f 1,lit points],f 3]
noncomputable def launch (D : ℕ) (points : Word) := route D [1,2,3] (launchW D points)
theorem launch_run (D : ℕ) (points : Word) (board slopes st : List Bool) (h : (encodeTuple [board,slopes,st]).length≤D) :
    (launch D points).M.run (encodeTuple [board,slopes,st])=PMF.pure (encodeTuple [board,slopes,encodeTuple [board,points],st]) := by
  rw [launch,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[board,slopes,st]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [launchW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l board (by simp)), List.take_of_length_le (l slopes (by simp)), List.take_of_length_le (l st (by simp))]

def drawW (D : ℕ)  := let f := field D; tuple [lit [],f 1,f 2,f 3,f 4]
noncomputable def draw (D : ℕ)  := route D [1,2,3,4] (drawW D )
theorem draw_run (D : ℕ)  (raw slopes label st : List Bool) (h : (encodeTuple [raw,slopes,label,st]).length≤D) :
    (draw D ).M.run (encodeTuple [raw,slopes,label,st])=PMF.pure (encodeTuple [[],raw,slopes,label,st]) := by
  rw [draw,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[raw,slopes,label,st]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [drawW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l raw (by simp)), List.take_of_length_le (l slopes (by simp)), List.take_of_length_le (l label (by simp)), List.take_of_length_le (l st (by simp))]

def splitRawW (D : ℕ)  := let f := field D; cat (f 2) (tuple [f 1,f 3,f 4,f 5])
noncomputable def splitRaw (D : ℕ)  := route D [1,2,3,4,5] (splitRawW D )
theorem splitRaw_run (D : ℕ)  (salt raw slopes label st : List Bool) (h : (encodeTuple [salt,raw,slopes,label,st]).length≤D) :
    (splitRaw D ).M.run (encodeTuple [salt,raw,slopes,label,st])=PMF.pure (raw++encodeTuple [salt,slopes,label,st]) := by
  rw [splitRaw,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[salt,raw,slopes,label,st]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [splitRawW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l salt (by simp)), List.take_of_length_le (l raw (by simp)), List.take_of_length_le (l slopes (by simp)), List.take_of_length_le (l label (by simp)), List.take_of_length_le (l st (by simp))]

def queryW (D : ℕ)  := let f := field D; tuple [tuple [lit [],f 8,tuple [f 7,f 1,f 5]],tuple [f 1,f 2,f 3,f 4],f 5,f 6]
noncomputable def query (D : ℕ)  := route D [1,2,3,4,5,6,7,8] (queryW D )
theorem query_run (D : ℕ)  (a s u v salt slopes label st : List Bool) (h : (encodeTuple [a,s,u,v,salt,slopes,label,st]).length≤D) :
    (query D ).M.run (encodeTuple [a,s,u,v,salt,slopes,label,st])=PMF.pure (encodeTuple [encodeTuple [[],st,encodeTuple [label,a,salt]],encodeTuple [a,s,u,v],salt,slopes]) := by
  rw [query,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[a,s,u,v,salt,slopes,label,st]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [queryW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l a (by simp)), List.take_of_length_le (l s (by simp)), List.take_of_length_le (l u (by simp)), List.take_of_length_le (l v (by simp)), List.take_of_length_le (l salt (by simp)), List.take_of_length_le (l slopes (by simp)), List.take_of_length_le (l label (by simp)), List.take_of_length_le (l st (by simp))]

def splitHashW (D : ℕ)  := let f := field D; cat (f 1) (tuple [f 2,f 3,f 4])
noncomputable def splitHash (D : ℕ)  := route D [1,2,3,4] (splitHashW D )
theorem splitHash_run (D : ℕ)  (result raw salt slopes : List Bool) (h : (encodeTuple [result,raw,salt,slopes]).length≤D) :
    (splitHash D ).M.run (encodeTuple [result,raw,salt,slopes])=PMF.pure (result++encodeTuple [raw,salt,slopes]) := by
  rw [splitHash,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[result,raw,salt,slopes]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [splitHashW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l result (by simp)), List.take_of_length_le (l raw (by simp)), List.take_of_length_le (l salt (by simp)), List.take_of_length_le (l slopes (by simp))]

def respondW (D : ℕ) (pad : Word) := let f := field D; tuple [tuple [cat (f 1) (lit pad),f 5,f 3],f 4,f 2]
noncomputable def respond (D : ℕ) (pad : Word) := route D [1,2,3,4,5] (respondW D pad)
theorem respond_run (D : ℕ) (pad : Word) (ch st raw salt slopes : List Bool) (h : (encodeTuple [ch,st,raw,salt,slopes]).length≤D) :
    (respond D pad).M.run (encodeTuple [ch,st,raw,salt,slopes])=PMF.pure (encodeTuple [encodeTuple [ch++pad,slopes,raw],salt,st]) := by
  rw [respond,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[ch,st,raw,salt,slopes]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [respondW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l ch (by simp)), List.take_of_length_le (l st (by simp)), List.take_of_length_le (l raw (by simp)), List.take_of_length_le (l salt (by simp)), List.take_of_length_le (l slopes (by simp))]

def finishW (D : ℕ)  := let f := field D; tuple [tuple [f 2,f 1],f 3]
noncomputable def finish (D : ℕ)  := route D [1,2,3] (finishW D )
theorem finish_run (D : ℕ)  (proof salt st : List Bool) (h : (encodeTuple [proof,salt,st]).length≤D) :
    (finish D ).M.run (encodeTuple [proof,salt,st])=PMF.pure (encodeTuple [encodeTuple [salt,proof],st]) := by
  rw [finish,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[proof,salt,st]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [finishW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l proof (by simp)), List.take_of_length_le (l salt (by simp)), List.take_of_length_le (l st (by simp))]

end Foundations.ThresholdVESSDealerRoutes
