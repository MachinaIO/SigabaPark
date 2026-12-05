import Definitions.Def_Foundations_OPRFOneMoreCacheExecution

open Foundations Foundations.OPRFOneMoreCacheExecution
open SigabaNeo Cslib ROM FSCacheTape OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreNativePorts
open OPRFOneMoreCacheTapes OPRFOneMoreFirstCache OPRFOneMoreOutputTape Cascade.RedLookup
variable {G Y : Type} [DecidableEq G]

theorem solution (C : Codec G Y) (U : PMF G) (power : G → G) (m n : ℕ) (T : ROM.Table)
    (s : Cache Word G Y) (rep : Represents C.group T s) (x : Word) (g : G)
    (hit : s.first.lookup x=some g) (hm : T.length≤m) (hx : x.length≤n) (ht : (wire T).length≤n)
    (ledger : Ledger G) :
    first m n (fun w => oracle C U power (0,w)) x (wire T) s.first.length ledger =
      PMF.pure (encodeTuple [groupEntry C.group ((inputs s).idxOf x) g,wire T],ledger) := by
  exact Foundations.OPRFOneMoreCacheExecution.first_hit C U power m n T s rep x g hit hm hx ht ledger
