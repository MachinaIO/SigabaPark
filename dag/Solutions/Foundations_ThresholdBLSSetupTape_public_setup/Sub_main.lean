import Definitions.Def_Foundations_ThresholdBLSSetupTape

open Foundations
open Foundations.ThresholdBLSSetupTape
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing
open ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSVectors
open ThresholdBLSTwistPorts (pointSize point_len)
open ThresholdBLSEmbedding RSAHashWires RSAHashStages ShamirRoot
open PrimeShamirTapeSchemes (pack)
variable (P : Certified.Params) {N d : ℕ}

theorem solution (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P))
    (u : Fin d → F P) (a : F P) (t : ℕ) :
    (machine P (entry P mat) (slope P mat u) t).run (encodeTuple [P.val.g2 a.val])=
      (ThresholdBLSCoins.vector P t).map (fun r : Fin d → F P => encodeTuple [
        encodeTuple (List.ofFn fun i => P.val.g2 (mat i (a,r+a • u)).val),
        pack (ThresholdBLSSetupMatrix.wordWidth P) (offset P mat r),P.val.g2 a.val]) := by
  apply Foundations.ThresholdBLSSetupTape.setup <;> assumption
