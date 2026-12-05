import Definitions.Def_Foundations_FDHRuntimeImage

open Foundations FDHRuntimeImage
open SigabaNeo Cslib ROM IDHostCircuit MerkleBounds FDHRuntimeWires
open SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM
open Foundations.FDHRuntimeImage

/-- The native forward evaluator takes the public key from the runtime register packet while carrying the same hidden simulator store through evaluation. -/
theorem solution (B : ℕ) (M : Machine) (pw pk root st : Word)
    (fit : (encodeTuple [encodeTuple [pw,pk],root,st]).length≤B) :
    (FDHRuntimeImage.machine B M).run (encodeTuple [encodeTuple [pw,pk],root,st]) =
      (M.run (encodeTuple [pw,pk,root])).map (fun w => encodeTuple [StreamCipher.dec1 w,st]) := by
  exact FDHRuntimeImage.run B M pw pk root st fit
