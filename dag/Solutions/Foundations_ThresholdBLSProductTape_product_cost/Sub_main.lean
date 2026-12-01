import Definitions.Def_Foundations_ThresholdBLSProductTape

open Foundations
open Foundations.ThresholdBLSProductTape
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear
open Cslib.Crypto.Protocols.SecretSharing
open ThresholdBLSMaskChoice (Entry)
variable {q : ℕ} [NeZero q]

theorem solution (w : ℕ) (xs : List (ZMod q)) :
    (machine w xs).cost ≤ 500000*(1000000000000000000*(xs.length+xs.length*(w+w+8)+12)^3)*
      (100000000000000000000000000*(xs.length*w+(2*w+3+(xs.length*(2*w+6)+1))+10)^5) := by
  apply Foundations.ThresholdBLSProductTape.cost <;> assumption
