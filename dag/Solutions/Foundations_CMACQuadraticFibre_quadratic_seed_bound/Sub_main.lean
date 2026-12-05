import Definitions.Def_Foundations_CMACQuadraticFibre

open SigabaNeo Cslib Foundations Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.HashComposeMachineView
open Foundations.CMACQuadraticFibre

theorem solution {n : ℕ} (hn : 0<n) (a b : Bool) (r w : W) :
    (Finset.univ.filter (fun s : Block n => poly a b r s=w)).card≤4 := by
  exact Foundations.CMACQuadraticFibre.fibre hn a b r w
