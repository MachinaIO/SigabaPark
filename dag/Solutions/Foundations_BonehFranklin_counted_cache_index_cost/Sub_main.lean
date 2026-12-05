import Definitions.Def_Foundations_BonehFranklinCacheIndex

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.CacheIndex
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM

theorem solution (E n B : ℕ) :
    (machine E n B).cost≤(GGMHM.KM+6*3^42*65*241)*(B+(n+1)*(8*E+20)+2)^2 :=
  Foundations.BonehFranklin.CacheIndex.cost E n B
