import Definitions.Def_Foundations_BonehFranklinIndexedCacheTape

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.IndexedCacheTape
open SigabaNeo Cslib IndexedSimulator ShamirRoot Cascade.PacketRoute Yao.PrepWriter
open scoped ENNReal

theorem solution (P : CP) (E N idx B : ℕ) (q : Word) (s : Cache P) (v : Fin P.val.q)
    (hn : s.length≤N) (hold : ∀ e∈repr P s,GGMHM.EntOK E e)
    (fresh : ∀ r, GGMHM.EntOK E (q,entry P r))
    (room : q.length+(wire P s).length+(entry P (some v)).2.length≤B) :
    let r := update P idx q s v
    (stage E N idx B).M.run (encodeTuple [q,wire P s,(entry P (some v)).2])=PMF.pure (answer P r.1 r.2) :=
  Foundations.BonehFranklin.IndexedCacheTape.run P E N idx B q s v hn hold fresh room
