import Definitions.Def_Foundations_IDGeneratedMarked

open Foundations
open SigabaNeo Cslib IDHostCircuit IDNormalizedPorts IDCheckedRegisters IDMarkedFamily IDMarkedResume
open IDMarkedClient (clipped)
open Foundations.IDGeneratedMarked

/-- A single runtime machine reads the ordinary challenger's public game input. The selected slot and adversary output have their original joint distribution after honest key generation. -/
theorem Foundations.IDGeneratedMarked.honest_projection (p : ID.Params) (I : Impl ID.sig) (r h : ℕ) (A : Machine 4) (j : Fin r)
    (keep : W → W → W) (g : W → W → W → W → Prop)
    (laws : ∀ k∈(ID.gen p I).support,IDDirectBridge.Laws p I h k.1 (keep k.1) (g k.1)) :
    let cfg := IDGeneratedSessions.config p I r h A
    (ID.exp p I ID.Attack.eavesdropping (machine ⟨cfg,j,IDHonestReply.limit I⟩ A))=
      (IDRepeatedHost.real r p I A).map (fun a => (a.1,a.2.2 j)) := by
  sorry
