import Definitions.Def_Foundations_BonehBoyenSGMachine

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SGMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ShamirRoot RSAHashWires RSAHashStages CurveField

theorem solution (g : Group) (hv : g.curve.Valid) (hq : 1<g.q)
    (p : PRF.Params) (i : Impl PRF.sig) (wf : PRF.WellFormed p i)
    (hin : Sampler.width g.q=p.inLen) (hout : W g.q≤p.outLen)
    (hdr k : Word) (hk : k.length=p.keyLen) (l : ℕ) (hl : l≤g.q.log2)
    (a b m : Fin g.q) (hm : m.val<2^l) :
    (stage g p i hdr.length l).M.run (encodeTuple [hdr,keyWord g a b k,toBits l m.val]) =
      (SG.sign g p i ⟨a,b,k⟩ m).map
        (fun s => encodeTuple [SignMachine.signature g s.1 s.2]) := by
  apply Foundations.BonehBoyen.SGMachine.run <;> assumption
