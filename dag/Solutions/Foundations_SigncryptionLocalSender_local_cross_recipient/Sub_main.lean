import Definitions.Def_Foundations_SigncryptionLocalSender

open Foundations Foundations.SigncryptionLocalSender SigabaNeo
open Foundations.EncryptThenSignChannel (Config)

theorem solution (g : Config) (T : ℕ) (sp : Signature.Params) (S : Impl Signature.sig) (sk q : (List Bool)) (hq : q.length≤T) :
    let r:=EncryptThenSignRecipients.parse (bound g T sp S sk) q
    (machine g T sp S sk).run (encodeTuple [[],q])=(EncryptThenSignRecipients.encrypt g r).bind fun c =>
      (Signature.sign sp S sk (encodeTuple [c,r.1])).map fun sig=>encodeTuple [encodeTuple [c,sig],[]] := by
  exact Foundations.SigncryptionLocalSender.encrypt g T sp S sk q hq
