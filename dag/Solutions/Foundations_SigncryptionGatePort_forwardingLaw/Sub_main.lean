import Definitions.Def_Foundations_SigncryptionGatePort

open Foundations SigncryptionGatePort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM
open SigncryptionGateTape
open Foundations.SigncryptionGatePort

/-- The native protected-AE port suppresses ineligible calls without altering the external state, and updates the private flag on eligible calls. -/
theorem solution {n : ℕ} {U : Type} (O : Fin n × Word → StateT U PMF Word) (j : Fin n)
    (always select live : Bool) (Q L : ℕ) (q : Word) (hq : q.length≤Q) :
    Relay.FwdRuns O (port j always select Q L) (Inline.layout q [] (flag live)) (fun u =>
      (step O j always select L q (live,u)).map (fun z => (Inline.layout q z.1 (flag z.2.1),z.2.2))) := by
  exact SigncryptionGatePort.runs O j always select live Q L q hq
