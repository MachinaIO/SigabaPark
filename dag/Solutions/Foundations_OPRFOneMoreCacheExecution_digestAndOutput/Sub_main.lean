import Definitions.Def_Foundations_OPRFOneMoreCacheExecution

open Foundations Foundations.OPRFOneMoreCacheExecution
open SigabaNeo Cslib ROM FSCacheTape OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreNativePorts
open OPRFOneMoreCacheTapes OPRFOneMoreFirstCache OPRFOneMoreOutputTape Cascade.RedLookup
variable {G Y : Type} [DecidableEq G]

theorem solution (C : Codec G Word) (m n ell : ℕ) (s : Cache Word G Word) (x : Word) (g : G)
    (hm : s.second.length≤m) (hl : ell≤n) (hx : (secondKey C.group x g).length≤n)
    (ht : (wire (secondTable C.group s)).length≤n) (hi : (unary (assign s (x,g)).1).length≤n)
    (hg : (C.group g).length≤n) (ho : (output C s).length≤n) :
    second m n ell (secondKey C.group x g) (unary (assign s (x,g)).1) (C.group g)
      (wire (secondTable C.group s)) (output C s) =
      (secondLaw (uniformWord ell) s x g).map fun r =>
        (encodeTuple [r.1,wire (secondTable C.group r.2)],output C r.2) := by
  exact Foundations.OPRFOneMoreCacheExecution.second_run C m n ell s x g hm hl hx ht hi hg ho
