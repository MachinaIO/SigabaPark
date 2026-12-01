import Definitions.Def_Foundations_DHROMInteractiveReader

open Foundations DHROMInteractiveReader
open SigabaNeo Cslib ROM ROMKDF CacheEncoding DHROMTerminalReader
open Foundations.DHROMInteractiveReader

/-- The native mixed-port ROM implementation preserves the joint law of arbitrary stateful decision replies and terminal log reads. -/
theorem solution {k : ℕ} {U : Type} (h : ROM.Params) (P : Machine) (B : Machine ((k+1)+1))
    (O : Fin k × Word → StateT U PMF Word) (input : Word) (u : U)
    (small : ∀ q v r,r∈(O q v).support → r.1.length≤1) :
    (native h P B).runWith O input u =
      (B.runWith (host h P O) input (empty,u)).map (fun z => (z.1,z.2.2)) := by
  exact DHROMInteractiveReader.exactRun h P B O input u small
