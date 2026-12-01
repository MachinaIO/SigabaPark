import Definitions.Def_Foundations_SealedTagWideSecurity

open Foundations
open Cslib SigabaNeo Probability.PMF SealedTagSwitch
open Foundations.SealedTagWideSecurity

theorem solution (s k v d L m : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s k (v+d) m) I)
    (hs : PRF.Secure (params s k (v+d) m) I) (hl : L≤2^d) (A : Machine 1) (x : W) :
    let game := play v d L m hl A x
    IndistBits s (fixFactor x.length*(SealedTagWidePort.overhead v d L m hl A*A.cost))
      (outputsOne ((keyed s k (v+d) m I).bind game)) (outputsOne ((uniformOfFintype _).bind game)) := by
  exact SealedTagWideSecurity.security s k v d L m I hf hs hl A x
