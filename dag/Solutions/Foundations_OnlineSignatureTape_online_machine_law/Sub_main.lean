import Definitions.Def_Foundations_OnlineSignatureTape

open Foundations Foundations.OnlineSignatureTape SigabaNeo CertifiedStream

theorem solution (p : Signature.Params) (one : Impl Signature.sig) (sk m pk cert : W) (B : ℕ)
    (hp : (Signature.paramsWord p).length<B) (hs : sk.length<B) (hm : m.length<B)
    (hk : pk.length<B) (hc : cert.length<B) (ht : (one.machine Signature.Alg.sign).time < B) :
    (machine p one B).run (encodeTuple [sk,m,pk,cert]) =
      (CertifiedStream.online p one ((pk,sk),cert) m).map (fun o => encodeTuple [o.1,o.2.1,o.2.2]) := by
  exact Foundations.OnlineSignatureTape.law p one sk m pk cert B hp hs hm hk hc ht
