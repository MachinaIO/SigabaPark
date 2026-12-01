import Definitions.Def_Foundations_FDHRuntimeWires

open Foundations FDHRuntimeWires
open SigabaNeo Cslib ROM IDHostCircuit MerkleBounds
open Foundations.FDHRuntimeWires

/-- The native candidate parser returns the exact forgery component on every bounded bitstring, including malformed tuples. -/
theorem Foundations.FDHRuntimeWires.validatedCandidate (B : ℕ) (w : Word) (hw : w.length≤B) :
    (decoder B).run w=PMF.pure (FDHDynamicExtraction.candidate w) := by sorry
