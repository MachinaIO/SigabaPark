import Definitions.Def_Foundations_BonehBoyenAdaptiveForgery

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.AdaptiveForgery
open SigabaNeo SigabaNeo.Lattices.Algo Cslib
open scoped ENNReal

theorem solution (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (p : Signature.Params)
    (I : Impl Signature.sig) (l t Q : ℕ)
    (hi : I.machine .sign = (RandomSigner.stage g (Signature.paramsWord p).length l t).M)
    (hl : l≤g.q.log2) (lens : ∀ m, Signature.IsMsg p m → m.length=l)
    (a b : Fin g.q) (H : Pairing.BasePoint) (hH : CurvePoint.reduced g.curve H)
    (pk : Word) (A : Machine 1) (z : Signature.Outcome) :
    let input := encodeTuple [Signature.paramsWord p,pk]
    let sk := RandomSigner.skWord g a b H
    ((A.runWith (Signature.signOracle p I (some Q) sk) input []).bind (verdict p I pk)) z ≤
      ENNReal.ofReal (1+((g.q-1 : ℕ):ℝ)/2^t)^Q *
        ((A.runWith (oracle p Q (ideal g a b H)) input []).bind (verdict p I pk)) z := by
  apply Foundations.BonehBoyen.AdaptiveForgery.fixed_forgery <;> assumption
