import Definitions.Def_Foundations_BonehFranklinNativeLookup

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.NativeLookup
open SigabaNeo SigabaNeo.Tape.Prog Cslib IndexedSimulator IndexedCacheTape
open ROM (Word)
open scoped ENNReal

theorem solution (P : CP) (N L idx t : ℕ) (a β ρ z : Fin P.val.q) (pub : Bool) (q : Word) (s : State P)
    (len : q.length≤L) (n : s.cache.length≤N) (w : ∀ v∈s.cache,v.1.length≤L) :
    let d := ticket P a β ρ z
    BLSOnlineLoss.Dominates (BLSBoundedReduction.keep t)
      ((IndexedSimulator.get P idx q s).map fun v => snapshot P d pub v.1 v.2)
      ((machine P N L idx t).M.run (LookupPort.encoded P q s.cache (base P d pub) (marked d pub))) :=
  Foundations.BonehFranklin.NativeLookup.native P N L idx t a β ρ z pub q s len n w
