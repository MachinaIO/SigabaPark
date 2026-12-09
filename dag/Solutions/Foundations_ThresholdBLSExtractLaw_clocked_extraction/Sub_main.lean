import Definitions.Def_Foundations_ThresholdBLSExtractLaw

open Foundations
open Foundations.ThresholdBLSExtractLaw
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSAccountable
variable (P : Certified.Params) {N : ℕ}

theorem solution (a : Fin N → F P) (v : Fin N) (J : Finset (Fin N)) (t : ℕ) (h : F P) (s : W)
    (ok : accepts P (fun j => BLSAggregateROM.key P (scalar P (a j))) h t J s) (included : v∈J) :
    (ThresholdBLSExtractTape.machine P N).M.run
      (ThresholdBLSExtractTape.input P (ThresholdBLSFraming.leak P v a) (fun j => decide (j∈J)) (encode P h) s)=
      PMF.pure (sign P (a v) h) := by
  apply Foundations.ThresholdBLSExtractLaw.extract <;> assumption
