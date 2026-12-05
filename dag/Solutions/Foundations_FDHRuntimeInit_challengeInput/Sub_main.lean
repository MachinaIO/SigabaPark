import Definitions.Def_Foundations_FDHRuntimeInit

open Foundations FDHRuntimeInit
open SigabaNeo Cslib ROM IDHostCircuit MerkleBounds
open SigabaNeo.Tape.Prog GGMHM GlueP ElGamalM

/-- The native initializer builds the forger input, runtime image, pivot countdown and empty private cache from the actual one-wayness challenge. -/
theorem solution (a : Args) (tp pk y : Word) (fit : (encodeTuple [tp,pk,y]).length≤a.B) :
    (machine a).run (encodeTuple [tp,pk,y]) =
      PMF.pure (encodeTuple [encodeTuple [a.sigParams,pk],y,[],List.replicate a.index true,[]]) := by
  exact FDHRuntimeInit.run a tp pk y fit
