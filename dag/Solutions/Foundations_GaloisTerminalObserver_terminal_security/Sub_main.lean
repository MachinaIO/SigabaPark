import Definitions.Def_Foundations_GaloisTerminalObserver

open Foundations
open SigabaNeo Cslib GaloisBlockQueries
open GaloisRuntimeStream (W)
open SealedTagWideSecurity (guarded)
open Foundations.GaloisTerminalObserver

theorem solution (s k B L t : ℕ) (I : Impl BlockCipher.sig)
    (hc : BlockCipher.Correct (GaloisBlockIntegrity.params s k) I) (hs : BlockCipher.Secure (GaloisBlockIntegrity.params s k) I)
    (A : Machine 1) (x : W) :
    let experiment := fun g : Bits → Bits => game B L t A x (guarded g)
    IndistBits s (budget B L t A x) (outputsOne ((GaloisBlockIntegrity.keyed s k I).bind experiment))
      (outputsOne (GaloisBlockIntegrity.permutations.bind experiment)) := by
  exact GaloisTerminalObserver.security s k B L t I hc hs A x
