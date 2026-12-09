import Definitions.Def_Foundations_SigncryptionSignedReply
/-! # Local cross-recipient encrypt-then-sign service of the confidentiality reducer
The requesting recipient and supplied encryption key are read from the raw
request. The reducer encrypts with that key and signs with its actual local
sender key, preserving the resulting ciphertext while signing. -/
namespace Foundations.SigncryptionLocalSender
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange
open EncryptThenSignChannel (Config scale cipher)
open SigncryptionSignedReply (signer)
abbrev W := List Bool

def wrap (B : ℕ) (pw sk : W) : Move (cap B) :=
  (Move.copy 3 0).seq <| (Move.literal 4 pw).seq <| (Move.write 1 4 (by decide)).seq <|
  (Move.literal 4 sk).seq <| (Move.write 1 4 (by decide)).seq (Move.write 1 3 (by decide))
theorem prefixLaw (B : ℕ) (pw sk m : W) (hp : pw.length≤B) (hs : sk.length≤B) (hm : m.length≤8*(B+1)) :
    (router (wrap B pw sk).block).run m=PMF.pure (encodeTuple [pw,sk,m]) := by
  rw [run_move] <;> simp [wrap,Move.seq,Move.literal,Move.copy,Move.write,inputStore,cap,encodeTuple_cons,encodeTuple_nil,List.append_assoc] <;> omega
noncomputable def localSign (sp : Signature.Params) (S : Impl Signature.sig) (sk : W) (B : ℕ) :=
  (router (wrap B (Signature.paramsWord sp) sk).block).andThenLin (signer S)
noncomputable def bound (g : Config) (T : ℕ) (sp : Signature.Params) (S : Impl Signature.sig) (sk : W) :=
  scale g T (sk.length+(Signature.paramsWord sp).length+(signer S).time)
noncomputable def machine (g : Config) (T : ℕ) (sp : Signature.Params) (S : Impl Signature.sig) (sk : W) :=
  let B:=bound g T sp S sk
  (EncryptThenSignRecipients.prep g B).andThenLin ((Carry.onFirst (localSign sp S sk B) (64*(B+1))).andThenLin
    (router (SigncryptionSignedReply.pack B).block))
attribute [local irreducible] Machine.run Machine.andThenLin Carry.onFirst EncryptThenSignRecipients.prep router signer localSign
set_option maxRecDepth 8000 in
theorem encrypt (g : Config) (T : ℕ) (sp : Signature.Params) (S : Impl Signature.sig) (sk q : W) (hq : q.length≤T) :
    let r:=EncryptThenSignRecipients.parse (bound g T sp S sk) q
    (machine g T sp S sk).run (encodeTuple [[],q])=(EncryptThenSignRecipients.encrypt g r).bind fun c =>
      (Signature.sign sp S sk (encodeTuple [c,r.1])).map fun sig=>encodeTuple [encodeTuple [c,sig],[]] := by
  intro r
  let B:=bound g T sp S sk
  have prep:=EncryptThenSignRecipients.prepLaw g T (sk.length+(Signature.paramsWord sp).length+(signer S).time) q hq
  change (EncryptThenSignRecipients.prep g B).run (encodeTuple [[],q])=((EncryptThenSignRecipients.encrypt g r).map (EncryptThenSignRecipients.pair r.1)).map (fun z=>encodeTuple [z.1,z.2]) at prep
  rw [machine,Machine.run_andThenLin,prep,PMF.bind_map,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support;intro c hc
  have len:=(MLoop.length_le_time_of_mem_run (cipher g) (EncryptThenSignRecipients.args g r) c
    (by rwa [EncryptThenSignRecipients.enc])).trans (show (cipher g).time≤B by dsimp [B,bound,scale];omega)
  have rid : r.1.length≤B := (EncryptThenSignRecipients.bounds _ _).1.trans (hq.trans (by dsimp [B,bound,scale];omega))
  have signedWord : (encodeTuple [c,r.1]).length≤8*(B+1) := by simp [PRFMAC.length_two];omega
  have fits : (encodeTuple [encodeTuple [c,r.1],c]).length≤64*(B+1) := by simp [PRFMAC.length_two];omega
  have sg : (localSign sp S sk B).run (encodeTuple [c,r.1])=Signature.sign sp S sk (encodeTuple [c,r.1]) := by
    rw [localSign,Machine.run_andThenLin,prefixLaw _ _ _ _ (by dsimp [B,bound,scale];omega)
      (by dsimp [B,bound,scale];omega) signedWord,PMF.pure_bind,signer,RevocationTree.Call.single_run,Signature.sign,Glue.out1_eq_map _ _ rfl]
  simp only [Function.comp_apply,EncryptThenSignRecipients.pair]
  change ((Carry.onFirst (localSign sp S sk B) _).andThenLin _).run (encodeTuple [encodeTuple [c,r.1],c])=_
  rw [Machine.run_andThenLin,SigncryptionCrossOpen.preserve _ _ [c] _ fits,sg,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support;intro sig hs
  have eq : (signer S).run (encodeTuple [Signature.paramsWord sp,sk,encodeTuple [c,r.1]])=Signature.sign sp S sk (encodeTuple [c,r.1]) := by
    rw [signer,RevocationTree.Call.single_run,Signature.sign,Glue.out1_eq_map _ _ rfl]
  rw [←eq] at hs
  exact SigncryptionSignedReply.pack_run B c sig len ((MLoop.length_le_time_of_mem_run _ _ _ hs).trans (by dsimp [B,bound,scale];omega))
end Foundations.SigncryptionLocalSender
