import Definitions.Def_Foundations_ThresholdVESSBoardCheck
import Definitions.Def_Foundations_ThresholdGSPublicHashMachine

/-! Clocked variable-width packet routing for the public verifier. The
commitment used as the hash input is also the first field of the exact
transcript forwarded for comparison. -/
namespace Foundations.ThresholdVESSHashRoutes
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP
open Cascade.PacketRoute Yao.PrepWriter

def requestW (D : ℕ) (zero points : List Bool) := let f := field D; tuple [tuple [lit [],f 7,tuple [tuple [cat (framed (lit zero)) (f 1),lit points],f 2,f 6]],f 1,tuple [f 2,f 3,f 4,f 5]]
noncomputable def request (D : ℕ) (zero points : List Bool) := route D [1,2,3,4,5,6,7] (requestW D zero points)
theorem request_run (D : ℕ) (zero points : List Bool) (tail a s u v salt st : List Bool) (h : (encodeTuple [tail,a,s,u,v,salt,st]).length≤D) :
    (request D zero points).M.run (encodeTuple [tail,a,s,u,v,salt,st])=PMF.pure (encodeTuple [encodeTuple [[],st,encodeTuple [encodeTuple [MultiTapeTM.frame zero++tail,points],a,salt]],tail,encodeTuple [a,s,u,v]]) := by
  rw [request,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[tail,a,s,u,v,salt,st]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [requestW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l tail (by simp)), List.take_of_length_le (l a (by simp)), List.take_of_length_le (l s (by simp)), List.take_of_length_le (l u (by simp)), List.take_of_length_le (l v (by simp)), List.take_of_length_le (l salt (by simp)), List.take_of_length_le (l st (by simp))]

def spreadW (D : ℕ)  := let f := field D; cat (f 1) (tuple [f 2,f 3])
noncomputable def spread (D : ℕ)  := route D [1,2,3] (spreadW D )
theorem spread_run (D : ℕ)  (result tail raw : List Bool) (h : (encodeTuple [result,tail,raw]).length≤D) :
    (spread D ).M.run (encodeTuple [result,tail,raw])=PMF.pure (result++encodeTuple [tail,raw]) := by
  rw [spread,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[result,tail,raw]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [spreadW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l result (by simp)), List.take_of_length_le (l tail (by simp)), List.take_of_length_le (l raw (by simp))]

def decisionW (D : ℕ) (pad : List Bool) := let f := field D; tuple [tuple [cat (framed (cat (f 1) (lit pad))) (f 3),f 4],f 2]
noncomputable def decision (D : ℕ) (pad : List Bool) := route D [1,2,3,4] (decisionW D pad)
theorem decision_run (D : ℕ) (pad : List Bool) (ch st tail raw : List Bool) (h : (encodeTuple [ch,st,tail,raw]).length≤D) :
    (decision D pad).M.run (encodeTuple [ch,st,tail,raw])=PMF.pure (encodeTuple [encodeTuple [MultiTapeTM.frame (ch++pad)++tail,raw],st]) := by
  rw [decision,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[ch,st,tail,raw]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [decisionW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l ch (by simp)), List.take_of_length_le (l st (by simp)), List.take_of_length_le (l tail (by simp)), List.take_of_length_le (l raw (by simp))]

end Foundations.ThresholdVESSHashRoutes
