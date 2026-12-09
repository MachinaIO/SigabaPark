import Definitions.Def_Foundations_BonehBoyenRandomSigner

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.RandomSigner
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashStages RSAHashWires ShamirRoot CurveField

theorem solution (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (hdr : Word) (l t : ℕ)
    (hl : l≤g.q.log2) (a b m : Fin g.q) (hm : m.val<2^l)
    (H : Pairing.BasePoint) (hH : CurvePoint.reduced g.curve H) :
    (stage g hdr.length l t).M.run (encodeTuple [hdr,skWord g a b H,toBits l m.val]) =
      (NumberKit.expSampler (g.q-1) t).map fun j =>
        encodeTuple [SignMachine.signature g (SignMachine.nonce g a b m (j+1))
          (g.curve.smul (inverse g (j+1)) H)] := by
  apply Foundations.BonehBoyen.RandomSigner.run <;> assumption
