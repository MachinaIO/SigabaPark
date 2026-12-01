import Definitions.Def_Foundations_OPRFOneMoreTapeView
import Definitions.Def_Foundations_ThresholdAdaptiveForward

/-! # Native challenge and exponentiation calls for the one-more DH game

The challenger samples a fresh group element on port zero and records it before
replying. On port one it applies the secret exponent only to canonical group
encodings and increments the solve count. A bounded forwarding tape implements
both calls, preserving the reduction's private work register. -/
namespace Foundations.OPRFOneMoreNativePorts
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView
open SigabaNeo.Tape RejectionForward ThresholdAdaptiveForward
variable {G Y : Type}

noncomputable def oracle (C : Codec G Y) (U : PMF G) (power : G → G)
    (z : Fin 2 × ROM.Word) (s : Ledger G) : PMF (ROM.Word × Ledger G) :=
  if z.1=0 then U.map fun v => (C.group v,{s with challenges:=s.challenges++[v]})
  else match C.parse z.2 with
    | none => PMF.pure ([],s)
    | some v => PMF.pure (C.group (power v),{s with solves:=s.solves+1})

theorem challenge (C : Codec G Y) (U : PMF G) (power : G → G) (Q L B : ℕ)
    (req log : ROM.Word) (hq : req.length≤Q) (hs : log.length≤B) (len : ∀ g,(C.group g).length≤L) :
    Relay.FwdRuns (oracle C U power) (routine (0 : Fin 2) Q L B) (Inline.layout (m:=39) req [] log)
      (fun s => U.map fun v => (Inline.layout req (C.group v) log,{s with challenges:=s.challenges++[v]})) := by
  have h := runs (oracle C U power) (0 : Fin 2) Q L B req log hq hs
  simpa [oracle,PMF.map_comp,Function.comp_def,List.take_of_length_le (len _)] using h

theorem solve (C : Codec G Y) (U : PMF G) (power : G → G) (Q L B : ℕ)
    (v : G) (log : ROM.Word) (hq : (C.group v).length≤Q) (hs : log.length≤B)
    (len : (C.group (power v)).length≤L) :
    Relay.FwdRuns (oracle C U power) (routine (1 : Fin 2) Q L B) (Inline.layout (m:=39) (C.group v) [] log)
      (fun s => PMF.pure (Inline.layout (C.group v) (C.group (power v)) log,{s with solves:=s.solves+1})) := by
  simpa [oracle,C.groupLaw,List.take_of_length_le len] using
    runs (oracle C U power) (1 : Fin 2) Q L B (C.group v) log hq hs

theorem malformed (C : Codec G Y) (U : PMF G) (power : G → G) (Q L B : ℕ)
    (req log : ROM.Word) (bad : C.parse req=none) (hq : req.length≤Q) (hs : log.length≤B) :
    Relay.FwdRuns (oracle C U power) (routine (1 : Fin 2) Q L B) (Inline.layout (m:=39) req [] log)
      (fun s => PMF.pure (Inline.layout req [] log,s)) := by
  simpa [oracle,bad] using runs (oracle C U power) (1 : Fin 2) Q L B req log hq hs

end Foundations.OPRFOneMoreNativePorts
