import Definitions.Def_Foundations_RSARevealTimeoutDriver

open Foundations Foundations.RSARevealTimeoutDriver SigabaNeo

theorem Foundations.RSARevealTimeoutDriver.complete_table_gate (w : ℕ) (M : Machine) (n y : W) (rs : List W) (hn : n.length=w) (hy : y.length=w)
    (fit : ∀ v∈rs,v=[] ∨ v.length=w) :
    (gate w rs.length M).run (encodeTuple (n::y::rs))=
      if []∈rs then PMF.pure [] else M.run (encodeTuple (n::y::rs)) := by
  sorry
