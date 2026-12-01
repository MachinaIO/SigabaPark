import Definitions.Def_Foundations_OPRFOneMoreCacheExecution

open Foundations Foundations.OPRFOneMoreCacheExecution
open SigabaNeo Cslib ROM FSCacheTape OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreNativePorts
open OPRFOneMoreCacheTapes OPRFOneMoreFirstCache OPRFOneMoreOutputTape Cascade.RedLookup
variable {G Y : Type} [DecidableEq G]

theorem solution (C : Codec G Y) (U : PMF G) (power : G → G) (m n : ℕ) (T : ROM.Table)
    (s : Cache Word G Y) (rep : Represents C.group T s) (x : Word) (fresh : s.first.lookup x=none)
    (hm : T.length≤m) (hx : x.length≤n) (hc : ∀ v,(groupEntry C.group s.first.length v).length≤n)
    (ht : (wire T).length≤n) (ledger : Ledger G) :
    first m n (fun w => oracle C U power (0,w)) x (wire T) s.first.length ledger =
      U.map fun v => (encodeTuple [groupEntry C.group s.first.length v,
        wire ((x,groupEntry C.group s.first.length v)::T)],{ledger with challenges:=ledger.challenges++[v]}) := by
  exact Foundations.OPRFOneMoreCacheExecution.first_miss C U power m n T s rep x fresh hm hx hc ht ledger
