import Definitions.Def_Foundations_SigncryptionSixRelay
import Definitions.Def_Foundations_SigncryptionAuxRecipient
/-! # Signed six-port CCA transport after the identities have been fixed
The ports are left/right encryption, protected decryption, two local senders,
cross-sender decryption to the protected recipient, and local peer decryption.
The adapter accepts identity-admitted inputs. Cross-sender keys are carried
in requests; protected verification uses only the configured key. -/
namespace Foundations.SigncryptionSixChannels
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange
abbrev W := List Bool
structure Keys where
  sp : Signature.Params
  sig : Impl Signature.sig
  sender : EncryptThenSignChannel.Config
  senderVK : W
  senderSK : W
  receiverSK : W
  peerDecryptionSK : W
noncomputable def bound (k : Keys) (T L : ℕ) := T+L+k.senderVK.length+k.sender.sid.length+k.sender.rid.length+
  (Signature.paramsWord k.sp).length+(PKE.paramsWord k.sender.p).length+k.peerDecryptionSK.length+
  (SigncryptionCrossOpen.verifyM k.sig).time+(SigncryptionCrossOpen.decM k.sender.p k.sender.I).time+1
def front (B : ℕ) (vk sid : W) : Move (cap B) :=
  (Move.softRead 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 4 3 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 5 3 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 6 vk).seq <| (Move.write 7 6 (by decide)).seq <| (Move.literal 6 sid).seq <|
  (Move.write 7 6 (by decide)).seq <| (Move.write 7 4 (by decide)).seq <| (Move.write 7 5 (by decide)).seq <|
  (Move.write 1 7 (by decide)).seq (Move.write 1 8 (by decide))
def cross (B : ℕ) (sid : W) : Move (cap B) :=
  (Move.copy 3 0).seq <| (Move.softRead 4 3 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 5 4 (by decide) (by decide) (by decide)).seq <| (Move.softRead 6 4 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 7 sid).seq <| (Move.equal 6 7 8).seq <| Move.choose 8 (Move.copy 1 9) (Move.copy 1 0)
def remote (B : ℕ) : Move (cap B) :=
  (Move.softRead 3 0 (by decide) (by decide) (by decide)).seq (Move.write 1 3 (by decide))
def answer (B : ℕ) (decrypt : Bool) : Move (cap B) :=
  (Move.softRead 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 4 0 (by decide) (by decide) (by decide)).seq <|
  (if decrypt then (Move.equal 4 5 6).seq (Move.choose 6 (Move.literal 4 [false]) (Move.copy 6 5)) else Move.copy 6 5).seq <|
  (Move.write 1 4 (by decide)).seq (Move.write 1 5 (by decide))
def localInput (B : ℕ) (enc : Bool) : Move (cap B) :=
  (Move.softRead 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 4 3 (by decide) (by decide) (by decide)).seq <|
  if enc then (Move.write 1 5 (by decide)).seq (Move.write 1 4 (by decide)) else Move.copy 1 4
def wrap (B : ℕ) : Move (cap B) := (Move.write 1 0 (by decide)).seq (Move.write 1 3 (by decide))
noncomputable def pre (k : Keys) (B : ℕ) (j : Fin 6) : Machine :=
  let V:=SigncryptionVerifyRequest.machine (8*(B+1)) k.sp k.sig k.sender.rid
  if j=0 then router (remote B).block
  else if j=1 then (router (front B k.senderVK k.sender.sid).block).andThenLin V
  else if j=4 then V.andThenLin (router (cross B k.sender.sid).block)
  else router ((Move.copy 1 3 : Move (cap B)).block)
noncomputable def post (k : Keys) (T B : ℕ) (j : Fin 6) : Machine :=
  if j=2 ∨ j=3 then
    let g:=if j=2 then k.sender else {k.sender with sid:=k.sender.rid,rid:=k.sender.sid}
    (router (localInput B true).block).andThenLin (SigncryptionAuxRecipient.machine g T k.sp k.sig (if j=2 then k.senderSK else k.receiverSK))
  else if j=5 then
    let D:=SigncryptionCrossOpen.machine B k.sp k.sender.p k.sig k.sender.I k.peerDecryptionSK k.sender.sid
    (router (localInput B false).block).andThenLin (D.andThenLin (router (wrap D.time).block))
  else router (answer B (decide (j≠0))).block
noncomputable def config (k : Keys) (T L : ℕ) : SigncryptionSixRelay.Config :=
  let B:=bound k T L
  ⟨pre k B,post k T B,fun j=>if j=0 then PKE.encOp else PKE.decOp,L⟩
noncomputable def machine (k : Keys) (L E : ℕ) (A : Machine 6) :=
  SigncryptionSignedTransport.machine k.sp k.sender.sid k.senderSK k.sender.rid k.sig E
    (SigncryptionSixRelay.machine (config k A.time L) A)
theorem adaptive (k : Keys) (L E : ℕ) (A : Machine 6) {U : Type} (O : Fin 2 × W → StateT U PMF W) (x : W) (u : U) :
    let c:=config k A.time L
    let T:=(SigncryptionSixRelay.machine c A).time
    (machine k L E A).runWith O x u=(A.runWith (SigncryptionSixRelay.joint c
      (SigncryptionCCATransport.oracle (SigncryptionSignedTransport.law k.sp k.sender.sid k.senderSK k.sender.rid k.sig T E) O))
      x ([],u)).map fun r=>(r.1,r.2.2) := by
  intro c T
  unfold machine
  rw [SigncryptionSignedTransport.adaptive,SigncryptionSixRelay.adaptive]
end Foundations.SigncryptionSixChannels
