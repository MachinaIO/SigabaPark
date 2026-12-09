import Definitions.Def_Foundations_GaloisOnlineSecurity

open Foundations
open SigabaNeo Cslib Probability.PMF GaloisBlockQueries
open GaloisRuntimeStream (W)
open GaloisBlockIntegrity (params keyed round permutations)
open SealedTagWideSecurity (guarded)
open Foundations.GaloisOnlineSecurity

theorem solution (s k B L t : ℕ) (I : Impl BlockCipher.sig) (hc : BlockCipher.Correct (params s k) I)
    (hs : BlockCipher.Secure (params s k) I) (A : Machine 1) (x : W) :
    let game := view B L t A x
    IndistBits s (GaloisOnlineCipher.charge B L t A x*A.cost)
      (outputsOne ((keyed s k I).bind game)) (outputsOne (permutations.bind game)) := by
  exact GaloisOnlineSecurity.security s k B L t I hc hs A x
