import Definitions.Def_Foundations_ThresholdBLSFixedMask

open Foundations
open Foundations.ThresholdBLSFixedMask
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSOracle ThresholdBLSSecurity ThresholdBLSEmbedding
variable (P : Certified.Params) {I M R : Type} [Fintype M] [DecidableEq M]
variable [AddCommGroup R] [Module (F P) R] [Fintype R] (code : M ↪ W)

theorem solution (mat : I → ThresholdSpanSharing.Form (F P) R) (packet : (I → W) → W)
    (J : Finset I) (denied : ¬ThresholdSpanSharing.accepts mat J) (A : Client P J) (Q : ℕ) :
    ∃ u r : R, prob (game P code mat packet J A Q) ThresholdBLSIndependent.success ≤
      prob (ordinary P code Q (client P mat packet J u r A)) ThresholdBLSIndependent.success := by
  apply Foundations.ThresholdBLSFixedMask.mask <;> assumption
