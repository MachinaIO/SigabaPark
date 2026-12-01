import Definitions.Def_Foundations_BonehBoyenSigningDriver

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SigningDriver
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot AdaptiveForgery JournalPort
open Yao.PrepWriter Cascade.PacketRoute Cascade.PacketChain

theorem solution (p : Signature.Params) (l Q N : ℕ) (S : Stage) (A : Machine 1) (pk sk : (List Bool))
    (hp : pk.length≤N) (hs : sk.length≤N) (width : ∀ m, Signature.IsMsg p m ↔ m.length=l)
    (D : (List Bool) → PMF (List Bool)) (actual : ∀ m, Signature.IsMsg p m →
      S.M.run (encodeTuple [Signature.paramsWord p,sk,m])=(D m).map fun y => encodeTuple [y]) :
    (machine p l Q N S A).run (encoded pk sk Q [])=(A.runWith (oracle p Q D) pk []).map trace :=
  Foundations.BonehBoyen.SigningDriver.run p l Q N S A pk sk hp hs width D actual
