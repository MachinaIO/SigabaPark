import Definitions.Def_Foundations_BonehBoyenNativeSigningRelay

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.NativeSigningRelay
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ShamirRoot

theorem Foundations.BonehBoyen.randomized_native_signing_relay (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (p : Signature.Params) (l Q N t : ℕ)
    (hl : l≤g.q.log2) (width : ∀ m, Signature.IsMsg p m ↔ m.length=l)
    (a b : Fin g.q) (H : Pairing.BasePoint) (red : CurvePoint.reduced g.curve H) (pk : Word)
    (A : Machine 1) (other : Impl Signature.sig) (hp : (encodeTuple [Signature.paramsWord p,pk]).length≤N)
    (hs : (RandomSigner.skWord g a b H).length≤N) :
    let S := RandomSigner.stage g (Signature.paramsWord p).length l t
    let input := encodeTuple [Signature.paramsWord p,pk]
    let sk := RandomSigner.skWord g a b H
    (SigningDriver.machine p l Q N S A).run (JournalPort.encoded input sk Q [])=
      (A.runWith (Signature.signOracle p (SigningSlot.install other S) (some Q) sk) input []).map SigningDriver.trace := by sorry
