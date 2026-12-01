import Definitions.Def_Foundations_ThresholdBLSCoins

open Foundations
open Foundations.ThresholdBLSCoins
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSecurity ThresholdBLSRoster
open Probability.PMF
variable (P : Certified.Params) {J : Type} [Fintype J] [DecidableEq J]

theorem solution {M I : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
    (mat : I → ThresholdSpanSharing.Form (F P) (J → F P)) (packet : (I → W) → W)
    (L : Finset I) (denied : ¬ThresholdSpanSharing.accepts mat L) (A : Client P L) (t : ℕ) :
    ∃ u : J → F P,∀ Q, survival t^Fintype.card J*prob (game P code mat packet L A Q) (BLSMarking.eligible Q) ≤
      prob ((vector P t).bind (fun r => ordinary P code Q (ThresholdBLSFixedMask.client P mat packet L u r A)))
        (BLSMarking.eligible Q) := by
  apply Foundations.ThresholdBLSCoins.span <;> assumption
