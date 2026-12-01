import Definitions.Def_Foundations_DHROMTerminalReader

open Foundations DHROMTerminalReader
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM ROMKDF CacheEncoding DHROMDecisionHash
open Foundations.DHROMTerminalReader

/-- The compiled terminal decoder reads the complete public ROM log and preserves the cache. -/
theorem solution (h : ROM.Params) (T : ℕ) (P : Machine) (q : Word) (s : State)
    (hq : q.length≤T) (hs : BoundedHost.Good h T T s) :
    (reader h T P).run (encodeTuple [enc T s,q])=
      (P.run (log s)).map (fun y => encodeTuple [y,enc T s]) := by
  exact DHROMTerminalReader.readLaw h T P q s hq hs
