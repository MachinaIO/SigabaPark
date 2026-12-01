import Definitions.Def_Foundations_CMACSymbolicPrefix

open SigabaNeo Cslib Foundations Foundations.EncodedPRF Foundations.PrefixCBCExpansion
open Foundations.CMACSymbolicPrefix

theorem Foundations.CMACSymbolicPrefix.prefix_unique {n} (u v : DualFinalMask.Msg (Block n)) (h : (code u).IsPrefix (code v)) : u=v := by
  sorry
