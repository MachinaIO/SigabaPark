import Definitions.Def_Foundations_ThresholdGapOpening

open Foundations
open Foundations.ThresholdGapOpening
open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability.PMF
variable {N q : ℕ} [Fact q.Prime] {Y : Type}
open Foundations.ThresholdGapOpening

theorem Foundations.ThresholdGapOpening.adaptive_opening_privacy (p : Shamir.Params (ZMod q) (Fin N)) (r : ℕ)
    (next : Log N (ZMod q) → Fin N) (a b : ZMod q) :
    (uniformOfFintype (Shamir.Randomness p)).map (fun u => walk p.threshold next (Shamir.share p u a) r) =
    (uniformOfFintype (Shamir.Randomness p)).map (fun u => walk p.threshold next (Shamir.share p u b) r) := by
  sorry
