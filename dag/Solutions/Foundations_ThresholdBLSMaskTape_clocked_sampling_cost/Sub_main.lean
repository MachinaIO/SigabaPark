import Definitions.Def_Foundations_ThresholdBLSMaskTape

open Foundations
open Foundations.ThresholdBLSMaskTape
open SigabaNeo Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSCoins GenericThresholdSig.KeyLoop
open Probability.PMF
variable (P : Certified.Params)

theorem solution : ∃ C e : ℕ,∀ i : Inputs,(machine i.p i.rounds i.count i.post).cost ≤
    C*(width i.p+i.rounds+i.count+i.post.cost+1)^e := by
  apply Foundations.ThresholdBLSMaskTape.uniform_binary <;> assumption
