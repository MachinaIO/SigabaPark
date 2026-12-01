import Definitions.Def_Foundations_CMACSymbolicPrefix

open SigabaNeo Cslib Foundations Foundations.EncodedPRF Foundations.PrefixCBCExpansion
open Foundations.CMACSymbolicPrefix

theorem solution {n} (u v : DualFinalMask.Msg (Block n)) (h : (code u).IsPrefix (code v)) : u=v := by
  exact Foundations.CMACSymbolicPrefix.unique u v h
