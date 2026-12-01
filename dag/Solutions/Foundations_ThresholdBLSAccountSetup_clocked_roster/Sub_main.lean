import Definitions.Def_Foundations_ThresholdBLSAccountSetup

open Foundations
open Foundations.ThresholdBLSAccountSetup
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing
open ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSEmbedding
open ThresholdBLSTwistPorts (pointSize point_len)
open PrimeShamirTapeSchemes (pack)
open RSAHashWires RSAHashStages ShamirRoot
variable (P : Certified.Params) {n : ℕ}

theorem solution (v : Fin (n+1)) (state : W) (t : ℕ) (a : F P) :
    (machine P v state t).run (P.val.g2 a.val)=(ThresholdBLSCoins.vector P t).map (record P state v a) := by
  apply Foundations.ThresholdBLSAccountSetup.run <;> assumption
