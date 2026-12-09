import Definitions.Def_Foundations_OTProtocolSessions

open SigabaNeo Cslib Foundations Foundations.AdaptiveOTSessions Foundations.OTProtocolSessions Foundations.OTMaliciousSender
open scoped ENNReal

theorem solution {n : ℕ} (A : ReceiverAttack) (honest : Machine) (secret : List Bool)
    (S : ReceiverSimulator n) (get : Fin n → List Bool) (ε : ℝ≥0∞)
    (hs : ∀ h, Probability.CloseTo (receiverStep A honest secret h) ((idealStep S get h).map Prod.fst) ε)
    (t : ℕ) (history : List Bool) :
    Probability.CloseTo (sessions (receiverStep A honest secret) t history)
        ((logged S get t history).map Prod.fst) (t*ε) ∧
      ∀ z∈(logged S get t history).support, z.2.length≤t := by
  apply Foundations.OTProtocolSessions.receiver_sessions <;> assumption
