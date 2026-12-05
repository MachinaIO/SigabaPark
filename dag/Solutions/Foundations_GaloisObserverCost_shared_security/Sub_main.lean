import Definitions.Def_Foundations_GaloisObserverCost

open Foundations
open SigabaNeo Cslib Probability.PMF GaloisBlockQueries
open GaloisRuntimeStream (W)
open GaloisBlockIntegrity (params keyed round permutations)
open SealedTagWideSecurity (guarded)
open GaloisOnlineSecurity (host)
open Foundations.GaloisObserverCost

theorem solution (s k B L t : ℕ) (I : Impl BlockCipher.sig) (hc : BlockCipher.Correct (params s k) I)
    (hs : BlockCipher.Secure (params s k) I) (A : Machine 2) (x : W) :
    let game := view B L t A x
    IndistBits s (GaloisOnlinePorts.charge B L t A x*A.cost)
      (outputsOne ((keyed s k I).bind game)) (outputsOne (permutations.bind game)) := by
  exact GaloisObserverCost.security s k B L t I hc hs A x
