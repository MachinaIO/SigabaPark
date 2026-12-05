import Definitions.Def_Foundations_IDTranscript

open SigabaNeo Foundations Foundations.IDTranscript

/-- Theorem 19.3. A public-key transcript simulator replaces the adaptive transcript channel in the identification game and preserves the complete game output. -/
theorem Foundations.IDTranscript.eavesdrop_simulated (p : ID.Params) (I : Impl ID.sig) (sim : W → PMF W)
    (hs : ∀ k∈(ID.gen p I).support,sim k.1=transcript p I k.1 k.2) (A : Machine 4) :
    ID.exp p I ID.Attack.eavesdropping A = simulated p I sim A := by
  sorry
