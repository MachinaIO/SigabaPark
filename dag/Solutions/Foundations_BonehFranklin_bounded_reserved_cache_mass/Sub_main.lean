import Definitions.Def_Foundations_BonehFranklinSampledCache

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.SampledCache
open SigabaNeo Cslib IndexedSimulator ShamirRoot Cascade.PacketRoute Yao.PrepWriter IndexedCacheTape
open scoped ENNReal

theorem solution (P : CP) (E N idx B t : ℕ) (q : Word) (s : State P)
    (hn : s.cache.length≤N) (hold : ∀ e∈repr P s.cache,GGMHM.EntOK E e) (fresh : ∀ r,GGMHM.EntOK E (q,entry P r))
    (room : q.length+(wire P s.cache).length+(2*(P.val.q.log2+1)+1)≤B) :
    BLSOnlineLoss.Dominates (BLSBoundedReduction.keep t) ((get P idx q s).map (fun z => answer P z.1 z.2.cache))
      ((stage P E N idx B t).M.run (encodeTuple [q,wire P s.cache])) :=
  Foundations.BonehFranklin.SampledCache.mass P E N idx B t q s hn hold fresh room
