import Definitions.Def_Foundations_HORSNative

open Foundations Foundations.HORSNative SigabaNeo Foundations.GeneralLamport.Native

theorem solution (p : Params) (k m : W) (hk : k.length=p.p.keyLen) (hm : Signature.IsMsg p.q m) :
    Signature.sign p.q (config p).impl k m=PMF.pure (encodeTuple ((ordered (p.P m)).map (entry p k))) ∧
    ((config p).signature k m).length=p.ell*(2*p.p.outLen+1) := by
  exact Foundations.HORSNative.signing p k m hk hm
