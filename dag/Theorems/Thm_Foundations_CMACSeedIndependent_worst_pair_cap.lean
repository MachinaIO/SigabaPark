import Definitions.Def_Foundations_CMACSeedIndependent

open SigabaNeo Cslib Cslib.Crypto Foundations Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.HashComposeTrace
open Foundations.CMACSeedIndependent

theorem Foundations.CMACSeedIndependent.worst_pair_cap {n T} (hn : 0<n) (r : List Bool) (hr : r.length+1=n) :
    CMACPairCount.peak T hn (r++[true])≤4 := by
  sorry
