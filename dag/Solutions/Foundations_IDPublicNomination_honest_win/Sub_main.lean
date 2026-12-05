import Definitions.Def_Foundations_IDPublicNomination

open Foundations
open SigabaNeo Cslib IDHostCircuit IDNormalizedPorts IDSessionKernel
open Foundations.IDPublicNomination

/-- The simulator receives the public key on its ordinary input. The same compiled machine handles every generated key; its transcript draws are private coins. -/
theorem solution (p : ID.Params) (I : Impl ID.sig) (r h : ℕ) (A : Machine 4) (M : Machine)
    (keep : W → W → W) (g : W → W → W → W → Prop)
    (laws : ∀ k∈(ID.gen p I).support,IDDirectBridge.Laws p I h k.1 (keep k.1) (g k.1))
    (sim : ∀ k∈(ID.gen p I).support,M.run (IDRelayGame.input p k.1)=IDTranscript.transcript p I k.1 k.2) :
    let cfg := IDGeneratedSessions.config p I r h A
    (IDRepeatedHost.real r p I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome)=
      (ID.gen p I).bind (fun k => ((machine cfg A M).runWith
        (encoded (IDOriginalTranscript.fresh h)) (IDRelayGame.input p k.1) ()).map (fun a => !a.1.isEmpty)) := by
  exact generated p I r h A M keep g laws sim
