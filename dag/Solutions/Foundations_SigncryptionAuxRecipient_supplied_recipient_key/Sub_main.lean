import Definitions.Def_Foundations_SigncryptionAuxRecipient

open Foundations Foundations.SigncryptionAuxRecipient SigabaNeo
open Foundations.EncryptThenSignChannel (Config)

theorem solution (g : Config) (T : ℕ) (sp : Signature.Params) (S : Impl Signature.sig) (sk q : (List Bool)) (hq : q.length≤T) :
    let B:=SigncryptionLocalSender.bound (openConfig g T) T sp S sk
    let r:=EncryptThenSignRecipients.parse B q
    (machine g T sp S sk).run (encodeTuple [[],q])=(PKE.enc g.p g.I r.2.1 (encodeTuple [r.2.2,g.sid])).bind fun c =>
      (Signature.sign sp S sk (encodeTuple [c,r.1])).map fun sig=>encodeTuple [encodeTuple [c,sig],[]] := by
  exact Foundations.SigncryptionAuxRecipient.encrypt g T sp S sk q hq
