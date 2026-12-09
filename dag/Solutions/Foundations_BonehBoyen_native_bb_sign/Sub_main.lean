import Definitions.Def_Foundations_BonehBoyenSigningSlot

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SigningSlot
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ShamirRoot CurveField

theorem solution (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (p : Signature.Params)
    (other : Impl Signature.sig) (l t : ℕ) (hl : l≤g.q.log2)
    (a b m : Fin g.q) (hm : m.val<2^l) (H : Pairing.BasePoint) (hH : CurvePoint.reduced g.curve H) :
    let S := RandomSigner.stage g (Signature.paramsWord p).length l t
    ((install other S).machine .sign).cost≤S.bound ∧
      Signature.sign p (install other S) (RandomSigner.skWord g a b H) (toBits l m.val) =
        (NumberKit.expSampler (g.q-1) t).map fun j =>
          SignMachine.signature g (SignMachine.nonce g a b m (j+1)) (g.curve.smul (inverse g (j+1)) H) := by
  apply Foundations.BonehBoyen.SigningSlot.bb <;> assumption
