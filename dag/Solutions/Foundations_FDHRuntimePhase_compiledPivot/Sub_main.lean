import Definitions.Def_Foundations_FDHRuntimePhase

open Foundations FDHRuntimePhase
open SigabaNeo Cslib ROM IDHostCircuit MerkleBounds FDHRuntimeWires
open SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM
open FDHDynamicSlot
open Foundations.FDHRuntimePhase

/-- The native FDH pivot controller decrements its dynamic slot, installs the chosen message, and routes the runtime challenge and cache updates. -/
theorem solution (B : ℕ) (p : Phase) (q y normal old next : Word) (pub usable : Bool)
    (fit : (source p q y normal old next pub usable).length≤B) :
    (FDHRuntimePhase.machine B).run (source p q y normal old next pub usable)=PMF.pure (transition p q y normal old next pub usable) := by
  exact FDHRuntimePhase.run B p q y normal old next pub usable fit
