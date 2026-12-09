import Definitions.Def_Foundations_SigncryptionCCAIdentityWires
/-! # Signing the live challenge ciphertext for the protected recipient
The continuation signs exactly the pair of the returned ciphertext and the
fixed recipient identity. The original ciphertext remains on tape until the
signature is returned, including for randomized signature implementations. -/
namespace Foundations.SigncryptionSignedReply
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange
abbrev W := List Bool
def prep (B : ℕ) (pw sk rid : W) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <| (Move.copy 4 3).seq <|
  (Move.literal 5 rid).seq <| (Move.write 6 3 (by decide)).seq <| (Move.write 6 5 (by decide)).seq <|
  (Move.literal 5 pw).seq <| (Move.write 7 5 (by decide)).seq <| (Move.literal 5 sk).seq <|
  (Move.write 7 5 (by decide)).seq <| (Move.write 7 6 (by decide)).seq <|
  (Move.write 1 7 (by decide)).seq (Move.write 1 4 (by decide))
def pack (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <| (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 5 4 (by decide)).seq <| (Move.write 5 3 (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq (Move.write 1 6 (by decide))

theorem prep_run (B : ℕ) (pw sk rid c : W) (fit : ∀ x∈[pw,sk,rid,c],x.length≤B) :
    (router (prep B pw sk rid).block).run (encodeTuple [c])=
      PMF.pure (encodeTuple [encodeTuple [pw,sk,encodeTuple [c,rid]],c]) := by
  have a:=fit pw (by simp);have b:=fit sk (by simp);have d:=fit rid (by simp);have e:=fit c (by simp)
  rw [run_move] <;> simp [prep,Move.read,Move.seq,Move.write,Move.copy,Move.literal,
    inputStore,encodeTuple_cons,encodeTuple_nil,peel_single,cap,List.append_assoc] <;> omega

theorem pack_run (B : ℕ) (c sig : W) (hc : c.length≤B) (hs : sig.length≤B) :
    (router (pack B).block).run (encodeTuple [sig,c])=PMF.pure (encodeTuple [encodeTuple [c,sig],[]]) := by
  rw [run_move] <;> simp [pack,Move.read,Move.seq,Move.write,inputStore,encodeTuple_cons,encodeTuple_nil,
    peel_single,peel_frame,cap,List.append_assoc] <;> omega

noncomputable def signer (S : Impl Signature.sig) := RevocationTree.Call.single (S.machine Signature.Alg.sign)
noncomputable def reply (B : ℕ) (sp : Signature.Params) (S : Impl Signature.sig) (sk rid : W) :=
  (router (prep B (Signature.paramsWord sp) sk rid).block).andThenLin <|
    (Carry.onFirst (signer S) (64*(B+1))).andThenLin (router (pack B).block)

theorem signed (B : ℕ) (sp : Signature.Params) (S : Impl Signature.sig) (sk rid c : W)
    (fit : ∀ x∈[Signature.paramsWord sp,sk,rid,c],x.length≤B) (time : (signer S).time≤B) :
    (reply B sp S sk rid).run (MultiTapeTM.frame c)=
      (Signature.sign sp S sk (encodeTuple [c,rid])).map fun sig => encodeTuple [encodeTuple [c,sig],[]] := by
  have hp:=fit (Signature.paramsWord sp) (by simp);have hk:=fit sk (by simp);have hi:=fit rid (by simp);have hc:=fit c (by simp)
  let arg:=encodeTuple [Signature.paramsWord sp,sk,encodeTuple [c,rid]]
  have signLaw : (signer S).run arg=Signature.sign sp S sk (encodeTuple [c,rid]) := by
    rw [signer,RevocationTree.Call.single_run,Signature.sign,Glue.out1_eq_map _ _ rfl]
  rw [←encodeTuple_single,reply,Machine.run_andThenLin,prep_run _ _ _ _ _ fit,PMF.pure_bind,Machine.run_andThenLin]
  change ((Carry.onFirst (signer S) _).run (encodeTuple [arg,c])).bind _=_
  rw [SigncryptionCrossOpen.preserve (signer S) arg [c] _ (by simp [arg,GGM.length_encodeTuple'];omega),
    PMF.bind_map,←signLaw,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support;intro sig hs
  exact pack_run B c sig hc ((MLoop.length_le_time_of_mem_run _ _ _ hs).trans time)
end Foundations.SigncryptionSignedReply
