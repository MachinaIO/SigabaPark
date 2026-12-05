import Definitions.Def_Foundations_SealedTagPadNative

open Foundations
open SigabaNeo Cslib Probability.PMF SealedTagOneSignature SealedTagTrials
open SealedTagPadDriver (config)
open SealedTagCounterRows (wide)
open Foundations.SealedTagPadNative

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v d L m : ℕ) (hl : L≤2^d) (f : PRF.Funs (v+d) m)
    (A : Machine 1) (x y : W) :
    (machine p I k v d L m hl A x).runWith (ParallelRuntimeVector.host (SealedTagWideSecurity.guarded f)) y ()=
      (A.runWith (SealedTagPosterior.fixed p I k (wide v d L m hl f)) x []).map (fun z => (z.1,())) := by
  exact SealedTagPadNative.typed p I k v d L m hl f A x y
