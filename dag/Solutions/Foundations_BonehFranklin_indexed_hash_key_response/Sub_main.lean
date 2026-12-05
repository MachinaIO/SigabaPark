import Definitions.Def_Foundations_BonehFranklinCacheResponse

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.CacheResponse
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib IndexedSimulator
open Cascade.PacketRoute Yao.PrepWriter ShamirRoot IndexedCacheTape

theorem solution (P : CP) (B a : ℕ) (marked : Word) (r : Option (Fin P.val.q)) (s : Cache P)
    (tab : (wire P s).length≤B) (mk : marked.length≤B) :
    (stage P (room P B)).M.run (input P r s (P.val.g1 a) marked)=PMF.pure (packet P a marked r s) :=
  Foundations.BonehFranklin.CacheResponse.run P B a marked r s tab mk
