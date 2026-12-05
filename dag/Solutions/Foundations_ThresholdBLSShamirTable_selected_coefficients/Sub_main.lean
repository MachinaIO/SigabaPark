import Definitions.Def_Foundations_ThresholdBLSShamirTable

open Foundations Foundations.ThresholdBLSShamirTable
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource
open ThresholdBLSShamirDomain SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
variable (P : Certified.Params)

theorem solution {n d : ℕ} (hd : d<n) (hn : n<P.val.q) (i : Fin n) (a : F P) (r : Fin d → F P) :
    powers P n d (finProdFinEquiv (i,0))*a+
      ∑ j : Fin d,powers P n d (finProdFinEquiv (i,j.succ))*r j =
      ThresholdBLSShamir.matrix P (params P hd hn) i (a,r) := by
  apply Foundations.ThresholdBLSShamirTable.evaluation <;> assumption
