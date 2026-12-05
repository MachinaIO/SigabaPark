import Definitions.Def_Foundations_BonehBoyenSGNativePRF

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SGNativePRF
open SigabaNeo SigabaNeo.Lattices.Algo Cslib
open AdaptiveForgery

theorem solution (g : Group) (hv : g.curve.Valid) (hq : 1<g.q) (p : Signature.Params)
    (q : PRF.Params) (I : Impl PRF.sig) (wf : PRF.WellFormed q I)
    (hin : Sampler.width g.q=q.inLen) (hout : CurveField.W g.q≤q.outLen)
    (l Q : ℕ) (hl : l≤g.q.log2) (lens : ∀ m, Signature.IsMsg p m → m.length=l)
    (other : Impl Signature.sig) (D : PMF (Keys g))
    (keys : ∀ x ∈ D.support, x.2.2.2.length=q.keyLen) (A : Machine 1)
    (gen : Signature.keyGen p (SigningSlot.install other (SGMachine.stage g q I (Signature.paramsWord p).length l))=D.map (pair g)) :
    let V := SigningSlot.install other (SGMachine.stage g q I (Signature.paramsWord p).length l)
    Signature.forgeExp p V (some Q) A=full g p q I V Q D A :=
  Foundations.BonehBoyen.SGNativePRF.forgery g hv hq p q I wf hin hout l Q hl lens other D keys A gen
