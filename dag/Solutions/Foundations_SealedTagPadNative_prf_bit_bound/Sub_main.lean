import Definitions.Def_Foundations_SealedTagPadNative

open Foundations
open SigabaNeo Cslib Probability.PMF SealedTagOneSignature SealedTagTrials
open SealedTagPadDriver (config)
open SealedTagCounterRows (wide)
open Foundations.SealedTagPadNative

theorem solution (s b v d L m : ℕ) (J : Impl PRF.sig) (hf : PRF.WellFormed (SealedTagSwitch.params s b (v+d) m) J)
    (secure : PRF.Secure (SealedTagSwitch.params s b (v+d) m) J) (p : MAC.Params) (I : Impl MAC.sig) (k : W)
    (hl : L≤2^d) (A : Machine 1) (x : W) :
    let D := SealedTagPadDriver.machine p I k v (L*m) A
    let view := fun f : PRF.Funs (v+d) m => (A.runWith (SealedTagPosterior.fixed p I k (wide v d L m hl f)) x []).map
      (fun z => (z.1,()))
    IndistBits s (fixFactor x.length*(SealedTagWidePort.overhead v d L m hl D*
      (SealedTagPadDriver.charge (config p I k v (L*m) A.time)*A.cost)))
      (outputsOne ((SealedTagSwitch.keyed s b (v+d) m J).bind view))
      (outputsOne ((uniformOfFintype _).bind view)) := by
  exact SealedTagPadNative.security s b v d L m J hf secure p I k hl A x
