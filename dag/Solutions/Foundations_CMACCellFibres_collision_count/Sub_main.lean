import Definitions.Def_Foundations_CMACCellFibres

open SigabaNeo Cslib Foundations Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.CMACSymbolicPrefix
open Foundations.CMACCellFibres

theorem solution {n} (r : List Bool) (hr : r.length+1=n) (u v : Cell n) (ne : u≠v) :
    (Finset.univ.filter (fun s => value r s u=value r s v)).card≤4 := by
  exact Foundations.CMACCellFibres.cell r hr u v ne
