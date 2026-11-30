import Definitions.Def_Foundations_BonehBoyenSigningSlot

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SigningSlot
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ShamirRoot CurveField

theorem solution (g : Group) (hv : g.curve.Valid) (hq : 1<g.q)
    (p : PRF.Params) (i : Impl PRF.sig) (wf : PRF.WellFormed p i)
    (hin : Sampler.width g.q=p.inLen) (hout : W g.q≤p.outLen)
    (q : Signature.Params) (other : Impl Signature.sig)
    (k : Word) (hk : k.length=p.keyLen) (l : ℕ) (hl : l≤g.q.log2)
    (a b m : Fin g.q) (hm : m.val<2^l) :
    let S := SGMachine.stage g p i (Signature.paramsWord q).length l
    ((install other S).machine .sign).cost≤S.bound ∧
      Signature.sign q (install other S) (SGMachine.keyWord g a b k) (toBits l m.val) =
        (SG.sign g p i ⟨a,b,k⟩ m).map (fun s => SignMachine.signature g s.1 s.2) := by
  apply Foundations.BonehBoyen.SigningSlot.sg <;> assumption
