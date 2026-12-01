import Definitions.Def_Foundations_DHROMMixedLogBound

open Foundations DHROMMixedLogBound
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM ROMKDF DHROMDecisionHash Turing
open Foundations.DHROMMixedLogBound

/-- The mixed decision and hash client logs at most its native clock many public queries, and their framed encoding has the displayed quadratic length bound. -/
theorem solution {k : ℕ} {U : Type} (h : ROM.Params) (A : Machine (k+1))
    (O : Fin k × Word → StateT U PMF Word) (x : Word) (u : U) (r : Word × State × U)
    (hr : r∈(A.runWith (host (ROM.hash h true) O) x (empty,u)).support) :
    r.2.1.publicLog.length≤A.time ∧ (encodeTuple r.2.1.publicLog).length≤LogPort.cap A.time := by
  exact DHROMMixedLogBound.sizes h A O x u r hr
