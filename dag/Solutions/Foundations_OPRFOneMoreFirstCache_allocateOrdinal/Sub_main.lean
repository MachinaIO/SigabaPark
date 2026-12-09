import Definitions.Def_Foundations_OPRFOneMoreFirstCache

open Foundations Foundations.OPRFOneMoreFirstCache
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreCacheTapes FSCacheTape
variable {G Y : Type} [DecidableEq G]

theorem solution (code : G ↪ Word) (T : ROM.Table) (s : Cache Word G Y) (rep : Represents code T s)
    (x : Word) (v : G) (fresh : s.first.lookup x=none) (m n : ℕ)
    (hm : T.length≤m) (hx : x.length≤n) (hw : (groupEntry code s.first.length v).length≤n)
    (ht : (wire T).length≤n) :
    let cell := groupEntry code s.first.length v
    (given m n).run (encodeTuple [x,wire T,cell]) = PMF.pure (encodeTuple [cell,wire ((x,cell)::T)]) ∧
      Represents code ((x,cell)::T) (putFirst s x v) := by
  exact Foundations.OPRFOneMoreFirstCache.allocation code T s rep x v fresh m n hm hx hw ht
