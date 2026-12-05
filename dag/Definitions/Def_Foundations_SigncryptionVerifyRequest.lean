import Definitions.Def_Foundations_SigncryptionSignedTransport
/-! # Signature-checked forwarding of a cross-sender decryption request
The physical preprocessor checks the signature under the caller's verification
key and the fixed recipient identity. Its output is empty on rejection and is
the framed ciphertext and sender request on acceptance. -/
namespace Foundations.SigncryptionVerifyRequest
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange
abbrev W := List Bool
def prep (B : ℕ) (pw rid : W) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 3 (by decide) (by decide) (by decide)).seq <| (Move.read 5 3 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 3 (by decide) (by decide) (by decide)).seq <| (Move.read 7 3 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 8 6).seq <| (Move.literal 9 rid).seq <| (Move.write 10 6 (by decide)).seq <|
  (Move.write 10 9 (by decide)).seq <| (Move.literal 9 pw).seq <| (Move.write 11 9 (by decide)).seq <|
  (Move.write 11 4 (by decide)).seq <| (Move.write 11 10 (by decide)).seq <| (Move.write 11 7 (by decide)).seq <|
  (Move.write 12 8 (by decide)).seq <| (Move.write 12 5 (by decide)).seq <|
  (Move.write 1 11 (by decide)).seq (Move.write 1 12 (by decide))

theorem layout (B : ℕ) (pw rid vk sid c sig : W) (fit : ∀ x∈[pw,rid,vk,sid,c,sig],x.length≤B) :
    (router (prep B pw rid).block).run (encodeTuple [encodeTuple [vk,sid,c,sig],[]])=
      PMF.pure (encodeTuple [SigncryptionCrossWire.ver pw rid vk c sig,encodeTuple [c,sid]]) := by
  have a:=fit pw (by simp);have b:=fit rid (by simp);have d:=fit vk (by simp);have e:=fit sid (by simp)
  have f:=fit c (by simp);have g:=fit sig (by simp)
  rw [run_move] <;> simp [prep,SigncryptionCrossWire.ver,Move.seq,Move.read,Move.copy,Move.literal,Move.write,
    inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def guardM (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <| (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 5 [true]).seq <| (Move.equal 3 5 6).seq <|
  Move.choose 6 (Move.write 1 4 (by decide)) (Move.copy 1 7)
theorem guardLaw (B : ℕ) (v r : W) (hv : v.length≤B) (hr : r.length≤8*(B+1)) :
    (router (guardM B).block).run (encodeTuple [v,r])=PMF.pure (if v=[true] then encodeTuple [r] else []) := by
  have pv : peel (true :: true :: false :: MultiTapeTM.frame r)=([true],MultiTapeTM.frame r) := peel_frame [true] _
  by_cases good : v=[true] <;> rw [run_move] <;>
    simp [guardM,Move.seq,Move.read,Move.literal,Move.equal,Move.choose,Move.write,Move.copy,inputStore,hd,good,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,cap,List.append_assoc,
      show peel [true,true,false]=([true],[]) from rfl,pv] <;> omega
noncomputable def machine (B : ℕ) (sp : Signature.Params) (S : Impl Signature.sig) (rid : W) :=
  (router (prep B (Signature.paramsWord sp) rid).block).andThenLin
    ((Carry.onFirst (SigncryptionCrossOpen.verifyM S) (128*(B+1))).andThenLin (router (guardM B).block))
attribute [local irreducible] Machine.run Machine.andThenLin Carry.onFirst router
theorem decision (B : ℕ) (sp : Signature.Params) (S : Impl Signature.sig) (rid vk sid c sig : W)
    (fit : ∀ x∈[Signature.paramsWord sp,rid,vk,sid,c,sig],x.length≤B)
    (time : (SigncryptionCrossOpen.verifyM S).time≤B) :
    (machine B sp S rid).run (encodeTuple [encodeTuple [vk,sid,c,sig],[]])=
      (Signature.verify sp S vk (encodeTuple [c,rid]) sig).map
        fun v=>if v=[true] then encodeTuple [encodeTuple [c,sid]] else [] := by
  have a:=fit (Signature.paramsWord sp) (by simp);have b:=fit rid (by simp);have d:=fit vk (by simp)
  have e:=fit sid (by simp);have f:=fit c (by simp);have g:=fit sig (by simp)
  let v:=SigncryptionCrossWire.ver (Signature.paramsWord sp) rid vk c sig
  let req:=encodeTuple [c,sid]
  have ok : (encodeTuple [v,req]).length≤128*(B+1) := by simp [v,req,SigncryptionCrossWire.ver,GGM.length_encodeTuple'];omega
  have law : (SigncryptionCrossOpen.verifyM S).run v=Signature.verify sp S vk (encodeTuple [c,rid]) sig := by
    rw [SigncryptionCrossOpen.verifyM,RevocationTree.Call.single_run,Signature.verify,Glue.out1_eq_map _ _ rfl];rfl
  rw [machine,Machine.run_andThenLin,layout _ _ _ _ _ _ _ fit,PMF.pure_bind,Machine.run_andThenLin,
    SigncryptionCrossOpen.preserve _ v [req] _ ok,PMF.bind_map,←law,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support;intro word hw
  exact guardLaw B word req ((MLoop.length_le_time_of_mem_run _ _ _ hw).trans time) (by simp [req,PRFMAC.length_two];omega)
end Foundations.SigncryptionVerifyRequest
