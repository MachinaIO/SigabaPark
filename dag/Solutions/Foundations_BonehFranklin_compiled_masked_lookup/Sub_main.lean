import Definitions.Def_Foundations_BonehFranklinLookupPort

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.LookupPort
open SigabaNeo Cslib IndexedSimulator ShamirRoot Cascade.PacketRoute Yao.PrepWriter IndexedCacheTape
open scoped ENNReal

theorem solution (P : CP) (E N idx B t a : ℕ) (q marked : Word) (s : State P)
    (hn : s.cache.length≤N) (hold : ∀ e∈repr P s.cache,GGMHM.EntOK E e) (fresh : ∀ r,GGMHM.EntOK E (q,entry P r))
    (cap : q.length+(wire P s.cache).length+(2*(P.val.q.log2+1)+1)≤B) (mk : marked.length≤B)
    (next : ∀ r, (wire P ((q,r)::s.cache)).length≤B) :
    BLSOnlineLoss.Dominates (BLSBoundedReduction.keep t)
      ((IndexedSimulator.get P idx q s).map fun z => CacheResponse.packet P a marked z.1 z.2.cache)
      ((stage P E N idx B t).M.run (encoded P q s.cache (P.val.g1 a) marked)) :=
  Foundations.BonehFranklin.LookupPort.native P E N idx B t a q marked s hn hold fresh cap mk next
