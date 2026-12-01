import Definitions.Def_Foundations_SealedTagIntegrityNative

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM Probability.PMF SealedTagOneSignature SealedTagTrials
open SealedTagPadDriver (config)
open SealedTagCounterRows (wide)
open SealedTagPadNative (state proj)
open Foundations.SealedTagIntegrityNative

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v d L m t : ℕ) (hl : L≤2^d)
    (A : Machine 1) (x : W) (f : PRF.Funs (v+d) m) :
    let D := SealedTagIntegrityDriver.machine p I k v (L*m) t A
    SealedTagWideSecurity.play v d L m hl D x f=experiment p I k v d L m t hl A x f := by
  exact SealedTagIntegrityNative.observed p I k v d L m t hl A x f
