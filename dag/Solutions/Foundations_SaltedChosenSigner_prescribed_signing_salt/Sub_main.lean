import Definitions.Def_Foundations_SaltedChosenSigner

open Foundations Foundations.SaltedChosenSigner SigabaNeo
open Foundations.SaltedSignatureTape (W payload)

theorem solution (p : Signature.Params) (s : Impl Signature.sig) (mode : Bool) (b : ℕ) (H : Machine)
    (m r sk d : W) (hp : (Signature.paramsWord p).length≤b) (hm : m.length≤b)
    (hr : r.length≤b) (hs : sk.length≤b) (ht : H.time≤b) (eval : H.run (encodeTuple [m,r])=PMF.pure d) :
    (machine p s mode b H).run (encodeTuple [m,r,sk]) =
      (Signature.sign p s sk (payload mode r d)).map (fun sig => encodeTuple [sig,r]) := by
  exact Foundations.SaltedChosenSigner.law p s mode b H m r sk d hp hm hr hs ht eval
