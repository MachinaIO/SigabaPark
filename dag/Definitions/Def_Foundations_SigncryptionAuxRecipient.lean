import Definitions.Def_Foundations_SigncryptionLocalSender
/-! # Local signcryption under an arbitrary supplied recipient key
The protected-recipient override in the shared encryption component is
disabled by a reserved word longer than every admissible request. Thus the
supplied public key is used even when the recipient has a registered name. -/
namespace Foundations.SigncryptionAuxRecipient
open SigabaNeo Turing
open EncryptThenSignChannel (Config)
abbrev W := List Bool
def openConfig (g : Config) (T : ℕ) : Config := {g with rid:=List.replicate (T+1) false}
noncomputable def machine (g : Config) (T : ℕ) (sp : Signature.Params) (S : Impl Signature.sig) (sk : W) :=
  SigncryptionLocalSender.machine (openConfig g T) T sp S sk
theorem encrypt (g : Config) (T : ℕ) (sp : Signature.Params) (S : Impl Signature.sig) (sk q : W) (hq : q.length≤T) :
    let B:=SigncryptionLocalSender.bound (openConfig g T) T sp S sk
    let r:=EncryptThenSignRecipients.parse B q
    (machine g T sp S sk).run (encodeTuple [[],q])=(PKE.enc g.p g.I r.2.1 (encodeTuple [r.2.2,g.sid])).bind fun c =>
      (Signature.sign sp S sk (encodeTuple [c,r.1])).map fun sig=>encodeTuple [encodeTuple [c,sig],[]] := by
  intro B r
  have le:=((EncryptThenSignRecipients.bounds B q).1).trans hq
  have diff : r.1≠(openConfig g T).rid := by
    intro h
    have eq:=congrArg List.length h
    simp only [openConfig,List.length_replicate] at eq
    change r.1.length≤T at le;omega
  rw [machine,SigncryptionLocalSender.encrypt _ _ _ _ _ _ hq]
  change (PKE.enc g.p g.I (EncryptThenSignRecipients.pk (openConfig g T) r.1 r.2.1) _).bind _=_
  rw [EncryptThenSignRecipients.pk,if_neg diff]
  rfl
end Foundations.SigncryptionAuxRecipient
