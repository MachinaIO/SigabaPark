import Definitions.Def_Foundations_AKETranscriptMatch

open Foundations
open SigabaNeo Cslib AKEPartner
open AKETranscriptMatch

theorem Foundations.AKE.ake4_exact_flow_matching (pk c c₁ pk' c' c₁' : W) :
    ake4 pk c c₁=ake4 pk' c' c₁' ↔ pk=pk' ∧ c=c' ∧ c₁=c₁' := by
  sorry
