import Definitions.Def_Foundations_HashExtensionMulti

open Foundations Foundations.HashExtensionPair Foundations.HashExtensionBlock Foundations.PrefixFreePRF SigabaNeo

theorem solution (p : Params) (I : Impl PRF.sig) (hn : 0<p.blockLen)
    (wf : WellFormed p I) (sec : PrefixFreeSecure p I) (he : extendable p I)
    (Q : ℕ) (D : PMF {ms : List Msg // ms.length ≤ Q}) :
    prob (D.bind fun ms => listCheck p I ms.val) (·=true) ≤ (Q.choose 2 : ℝ)*errorBound p := by
  exact multi p I hn wf sec he Q D
