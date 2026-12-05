import Definitions.Def_Foundations_ThresholdVESSFixedProof
import Definitions.Def_Foundations_ThresholdGSBoundedHash

/-! Total proof decoding preserves the supplied bytes alongside all decoded
fields for the shape test and the malformed-proof hash request. -/
namespace Foundations.ThresholdVESSMalformedRoutes
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP
open Cascade.PacketRoute Yao.PrepWriter
open ThresholdVESSFixedProof (fixed fill pack)

def dupW (D : ℕ)  := let f := field D; tuple [f 1,f 1,f 2,f 3]
noncomputable def dup (D : ℕ)  := route D [1,2,3] (dupW D )
theorem dup_run (D : ℕ)  (proof tail st : List Bool) (h : (encodeTuple [proof,tail,st]).length≤D) :
    (dup D ).M.run (encodeTuple [proof,tail,st])=PMF.pure (encodeTuple [proof,proof,tail,st]) := by
  rw [dup,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[proof,tail,st]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [dupW,value_tuple,lit,cat,framed,test,ThresholdVESSFixedProof.fixed_value,SigabaNeo.Tape.hd,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l proof (by simp)), List.take_of_length_le (l tail (by simp)), List.take_of_length_le (l st (by simp))]

def unpairW (D : ℕ)  := let f := field D; cat (f 1) (tuple [f 2,f 3,f 4])
noncomputable def unpair (D : ℕ)  := route D [1,2,3,4] (unpairW D )
theorem unpair_run (D : ℕ)  (decoded proof tail st : List Bool) (h : (encodeTuple [decoded,proof,tail,st]).length≤D) :
    (unpair D ).M.run (encodeTuple [decoded,proof,tail,st])=PMF.pure (decoded++encodeTuple [proof,tail,st]) := by
  rw [unpair,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[decoded,proof,tail,st]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [unpairW,value_tuple,lit,cat,framed,test,ThresholdVESSFixedProof.fixed_value,SigabaNeo.Tape.hd,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l decoded (by simp)), List.take_of_length_le (l proof (by simp)), List.take_of_length_le (l tail (by simp)), List.take_of_length_le (l st (by simp))]

def exchangeW (D : ℕ)  := let f := field D; tuple [f 2,f 1,f 3,f 4,f 5]
noncomputable def exchange (D : ℕ)  := route D [1,2,3,4,5] (exchangeW D )
theorem exchange_run (D : ℕ)  (salt raw proof tail st : List Bool) (h : (encodeTuple [salt,raw,proof,tail,st]).length≤D) :
    (exchange D ).M.run (encodeTuple [salt,raw,proof,tail,st])=PMF.pure (encodeTuple [raw,salt,proof,tail,st]) := by
  rw [exchange,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[salt,raw,proof,tail,st]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [exchangeW,value_tuple,lit,cat,framed,test,ThresholdVESSFixedProof.fixed_value,SigabaNeo.Tape.hd,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l salt (by simp)), List.take_of_length_le (l raw (by simp)), List.take_of_length_le (l proof (by simp)), List.take_of_length_le (l tail (by simp)), List.take_of_length_le (l st (by simp))]

def unfourW (D : ℕ)  := let f := field D; cat (f 1) (tuple [f 2,f 3,f 4,f 5])
noncomputable def unfour (D : ℕ)  := route D [1,2,3,4,5] (unfourW D )
theorem unfour_run (D : ℕ)  (decoded salt proof tail st : List Bool) (h : (encodeTuple [decoded,salt,proof,tail,st]).length≤D) :
    (unfour D ).M.run (encodeTuple [decoded,salt,proof,tail,st])=PMF.pure (decoded++encodeTuple [salt,proof,tail,st]) := by
  rw [unfour,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[decoded,salt,proof,tail,st]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [unfourW,value_tuple,lit,cat,framed,test,ThresholdVESSFixedProof.fixed_value,SigabaNeo.Tape.hd,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l decoded (by simp)), List.take_of_length_le (l salt (by simp)), List.take_of_length_le (l proof (by simp)), List.take_of_length_le (l tail (by simp)), List.take_of_length_le (l st (by simp))]

def assembleW (D : ℕ) (n A S U V : ℕ) (zero points : Word) := let f := field D; tuple [tuple [f 6,tuple [fixed 5 n,tuple [fixed 1 A,fixed 2 S,fixed 3 U,fixed 4 V]]],tuple [f 7,f 1,f 2,f 3,f 4,f 5,f 8],tuple [lit [],f 8,tuple [tuple [cat (framed (lit zero)) (f 7),lit points],f 1,f 5]]]
noncomputable def assemble (D : ℕ) (n A S U V : ℕ) (zero points : Word) := route D [1,2,3,4,5,6,7,8] (assembleW D n A S U V zero points)
theorem assemble_run (D : ℕ) (n A S U V : ℕ) (zero points : Word) (a s u v salt proof tail st : List Bool) (h : (encodeTuple [a,s,u,v,salt,proof,tail,st]).length≤D) :
    (assemble D n A S U V zero points).M.run (encodeTuple [a,s,u,v,salt,proof,tail,st])=PMF.pure (encodeTuple [encodeTuple [proof,pack n A S U V salt a s u v],encodeTuple [tail,a,s,u,v,salt,st],encodeTuple [[],st,encodeTuple [encodeTuple [MultiTapeTM.frame zero++tail,points],a,salt]]]) := by
  rw [assemble,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[a,s,u,v,salt,proof,tail,st]) := (field_len _ _ hz).trans h
  unfold pack ThresholdVESSProgrammedProof.reply
  simp (config:={decide:=true}) [assembleW,value_tuple,lit,cat,framed,test,ThresholdVESSFixedProof.fixed_value,SigabaNeo.Tape.hd,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l a (by simp)), List.take_of_length_le (l s (by simp)), List.take_of_length_le (l u (by simp)), List.take_of_length_le (l v (by simp)), List.take_of_length_le (l salt (by simp)), List.take_of_length_le (l proof (by simp)), List.take_of_length_le (l tail (by simp)), List.take_of_length_le (l st (by simp))]

def branchW (D : ℕ)  := let f := field D; tuple [f 2,f 3,test 1 0 (lit []) (lit [true])]
noncomputable def branch (D : ℕ)  := route D [1,2,3] (branchW D )
theorem branch_run (D : ℕ)  (flag good bad : List Bool) (h : (encodeTuple [flag,good,bad]).length≤D) :
    (branch D ).M.run (encodeTuple [flag,good,bad])=PMF.pure (encodeTuple [good,bad,if flag.headD false then [] else [true]]) := by
  rw [branch,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[flag,good,bad]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [branchW,value_tuple,lit,cat,framed,test,ThresholdVESSFixedProof.fixed_value,SigabaNeo.Tape.hd,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l flag (by simp)), List.take_of_length_le (l good (by simp)), List.take_of_length_le (l bad (by simp))]

def rejectW (D : ℕ)  := let f := field D; tuple [lit [false],f 2]
noncomputable def reject (D : ℕ)  := route D [1,2] (rejectW D )
theorem reject_run (D : ℕ)  (ch st : List Bool) (h : (encodeTuple [ch,st]).length≤D) :
    (reject D ).M.run (encodeTuple [ch,st])=PMF.pure (encodeTuple [[false],st]) := by
  rw [reject,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (z) (hz : z∈[ch,st]) := (field_len _ _ hz).trans h
  simp (config:={decide:=true}) [rejectW,value_tuple,lit,cat,framed,test,ThresholdVESSFixedProof.fixed_value,SigabaNeo.Tape.hd,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l ch (by simp)), List.take_of_length_le (l st (by simp))]

end Foundations.ThresholdVESSMalformedRoutes
