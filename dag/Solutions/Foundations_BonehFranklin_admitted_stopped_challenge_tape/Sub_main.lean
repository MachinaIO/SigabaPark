import Definitions.Def_Foundations_BonehFranklinChallengePort

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.ChallengePort
open SigabaNeo SigabaNeo.Tape.Prog Cslib IndexedSimulator ShamirRoot Cascade.PacketRoute Cascade.PacketChain
open Yao.PrepWriter IndexedCacheTape
open scoped ENNReal

theorem solution (P : CP) (C : Components) (E N idx B t : ℕ) (d : Ticket) (q m : (List Bool)) (s : Cache P)
    (hn : s.length≤N) (old : ∀ e∈repr P s,GGMHM.EntOK E e) (fresh : ∀ r,GGMHM.EntOK E (q,entry P r))
    (cap : q.length+(wire P s).length+(2*(P.val.q.log2+1)+1)≤B)
    (hdr : d.header.length≤B) (target : d.target.length≤B) (msg : m.length≤B) :
    (stage P C E N idx B t).M.run (encodeTuple [q,wire P s,d.header,d.target,m])=
      (BLSBoundedSampler.boundedFin P.val.q t).bind fun v =>
        let z := update P idx q s v
        out P C d m z.1 z.2 :=
  Foundations.BonehFranklin.ChallengePort.run P C E N idx B t d q m s hn old fresh cap hdr target msg
