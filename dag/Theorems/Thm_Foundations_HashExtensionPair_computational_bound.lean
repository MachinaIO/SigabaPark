import Definitions.Def_Foundations_HashExtensionSecurity

open Foundations Foundations.HashExtensionPair Foundations.HashExtensionBlock Foundations.PrefixFreePRF SigabaNeo

theorem Foundations.HashExtensionPair.computational_bound (p : Params) (I : Impl PRF.sig) (hn : 0<p.blockLen)
    (wf : WellFormed p I) (hs : PrefixFreeSecure p I) (he : extendable p I) (D : PMF (Msg × Msg)) :
    prob (D.bind fun st => check p I st.1 st.2) (·=true) ≤ errorBound p := by
  sorry
