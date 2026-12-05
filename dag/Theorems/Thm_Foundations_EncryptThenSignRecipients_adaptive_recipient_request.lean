import Definitions.Def_Foundations_EncryptThenSignRecipients

open Foundations Foundations.EncryptThenSignRecipients SigabaNeo
open Foundations.EncryptThenSignChannel (Config scale)
open Foundations.SignatureExchangeDriver (W)

theorem Foundations.EncryptThenSignRecipients.adaptive_recipient_request (g : Config) (T R : ℕ) (q : W) (hq : q.length≤T) :
    let B:=scale g T R
    let r:=parse B q
    (prep g B).run (encodeTuple [[],q])=
      ((encrypt g r).map (pair r.1)).map (fun x => encodeTuple [x.1,x.2]) := by
  sorry
