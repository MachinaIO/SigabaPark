import Definitions.Def_Foundations_GaloisOnlineCipher

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog EtMR NonceRouteWorkspace
open GaloisRuntimeStream (W)
open GaloisRoundExchange (Params)
open Foundations.GaloisOnlineCipher

theorem solution (B L t : ℕ) (A : Machine 1) (x y : W) (g : W → W) :
    let a := params B L t (runSource A x).time
    (machine B L t A x).runWith (ParallelRuntimeVector.host g) y ()=
      A.runWith (oracle a g ((g GaloisReservedFetch.zero).take 128)) x () := by
  exact GaloisOnlineCipher.adaptive B L t A x y g
