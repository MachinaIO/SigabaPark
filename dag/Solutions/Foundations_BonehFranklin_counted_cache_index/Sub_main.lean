import Definitions.Def_Foundations_BonehFranklinCacheIndex

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.CacheIndex
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM

theorem solution (E n B : ℕ) (s : GGM.VTable) (bound : ∀ e∈s,GGMHM.EntOK E e)
    (len : (Cascade.RedLookup.tableWord s).length≤B) :
    (machine E n B).run (Cascade.RedLookup.tableWord s) = PMF.pure [decide (s.length=n)] :=
  Foundations.BonehFranklin.CacheIndex.run_cache E n B s bound len
