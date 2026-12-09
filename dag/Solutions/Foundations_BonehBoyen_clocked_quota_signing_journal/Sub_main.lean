import Definitions.Def_Foundations_BonehBoyenJournalPort

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.JournalPort
open SigabaNeo SigabaNeo.Tape.Prog Cslib AdaptiveForgery ShamirRoot
open Yao.PrepWriter Cascade.PacketRoute Cascade.PacketChain

theorem solution (p : Signature.Params) (l B Q : ℕ) (S : Stage) (pk sk q : (List Bool)) (j : Journal)
    (width : ∀ m, Signature.IsMsg p m ↔ m.length=l)
    (D : (List Bool) → PMF (List Bool)) (actual : ∀ m, Signature.IsMsg p m →
      S.M.run (encodeTuple [Signature.paramsWord p,sk,m])=(D m).map fun y => encodeTuple [y])
    (h : (encodeTuple [q,encoded pk sk Q j]).length≤B) :
    (port p l B S).M.run (encodeTuple [q,encoded pk sk Q j])=
      (oracle p Q D (0,q) j).map (fun z => encodeTuple [z.1,encoded pk sk Q z.2]) :=
  Foundations.BonehBoyen.JournalPort.run p l B Q S pk sk q j width D actual h
