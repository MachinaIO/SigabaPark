import Definitions.Def_Foundations_BonehBoyenNativeSigningRelay

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.NativeSigningRelay
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ShamirRoot

theorem solution (g : Group) (hv : g.curve.Valid) (hq : 1<g.q) (p : Signature.Params) (q : PRF.Params)
    (I : Impl PRF.sig) (wf : PRF.WellFormed q I) (hin : Sampler.width g.q=q.inLen)
    (hout : CurveField.W g.q≤q.outLen) (l Q N : ℕ) (hl : l≤g.q.log2)
    (width : ∀ m, Signature.IsMsg p m ↔ m.length=l) (a b : Fin g.q) (key pk : Word)
    (hk : key.length=q.keyLen) (A : Machine 1) (other : Impl Signature.sig)
    (hp : (encodeTuple [Signature.paramsWord p,pk]).length≤N) (hs : (SGMachine.keyWord g a b key).length≤N) :
    let S := SGMachine.stage g q I (Signature.paramsWord p).length l
    let input := encodeTuple [Signature.paramsWord p,pk]
    let sk := SGMachine.keyWord g a b key
    (SigningDriver.machine p l Q N S A).run (JournalPort.encoded input sk Q [])=
      (A.runWith (Signature.signOracle p (SigningSlot.install other S) (some Q) sk) input []).map SigningDriver.trace :=
  Foundations.BonehBoyen.NativeSigningRelay.sg g hv hq p q I wf hin hout l Q N hl width a b key pk hk A other hp hs
