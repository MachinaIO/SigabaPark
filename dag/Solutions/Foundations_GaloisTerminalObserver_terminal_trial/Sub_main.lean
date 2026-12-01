import Definitions.Def_Foundations_GaloisTerminalObserver

open Foundations
open SigabaNeo Cslib GaloisBlockQueries
open GaloisRuntimeStream (W)
open SealedTagWideSecurity (guarded)
open Foundations.GaloisTerminalObserver

theorem solution (B L t : ℕ) (A : Machine 1) (x y : W) (g : W → W) :
    (machine B L t A x).runWith (ParallelRuntimeVector.host g) y ()=game B L t A x g := by
  exact GaloisTerminalObserver.native B L t A x y g
