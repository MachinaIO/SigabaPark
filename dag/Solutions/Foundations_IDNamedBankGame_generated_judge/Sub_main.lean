import Definitions.Def_Foundations_IDNamedBankGame

open Foundations
open SigabaNeo Cslib Probability SigmaProtocol IDNamedFork IDNormalizedPorts IDSessionKernel IDBankChronology
open Foundations.IDNamedBankGame

/-- The named verifier checks the actual commitment, sampled challenge and response. The probability equality includes all original coins and the generated transcript bank. -/
theorem solution (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (d : ID.Params) (I : Impl ID.sig)
    (A : Machine 4) (M : Machine) (y : W → R.Y) (keep : W → W → W)
    (laws : ∀ k∈(ID.gen d I).support,IDDirectBridge.Laws d I p.chalLen k.1 (keep k.1) (Accepting p J (y k.1)))
    (sim : ∀ k∈(ID.gen d I).support,M.run (IDRelayGame.input d k.1)=IDTranscript.transcript d I k.1 k.2) :
    let cfg := IDGeneratedSessions.config d I r p.chalLen A
    IDNativeForkGame.game r R p J (IDPublicNomination.machine cfg A M) (views R d I y)=
      (IDRepeatedHost.real r d I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome) := by
  exact coupled r R p J d I A M y keep laws sim
