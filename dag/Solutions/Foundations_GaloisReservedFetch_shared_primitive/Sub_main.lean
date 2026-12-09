import Definitions.Def_Foundations_GaloisReservedFetch

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog
open GaloisRuntimeStream (W)
open Foundations.GaloisReservedFetch

theorem solution (B L : ℕ) (A : Machine 1) (g : W → W) (width : ∀ q,(g q).length≤128) (x : W) :
    (machine B L A).runWith (ParallelRuntimeVector.host g) x () =
      A.runWith (GaloisAdaptiveStream.host B L g) (g zero) () := by
  exact GaloisReservedFetch.observer B L A g width x
