import Definitions.Def_Foundations_VerificationSelectorState

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib Turing VerificationReplay VerificationCapture
open VerificationDenyTape (history pair)
open VerificationSigningPacket (dest reply next)
open VerificationSigningGate (allowed mark)
open Foundations.VerificationSelectorState

theorem Foundations.VerificationSelectorState.journal_capacity {T L N : ℕ} {s : State} (h : Inv T L N s) :
    s.2.length≤N ∧ (∀ z∈s.2,(pair z).length<B T L) ∧
    (wire s.1).length≤C T L N ∧ (history s.2).length≤C T L N ∧ (enc s).length≤D T L N := by
  sorry
