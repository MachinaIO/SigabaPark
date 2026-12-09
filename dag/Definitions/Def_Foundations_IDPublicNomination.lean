import Definitions.Def_Foundations_IDGeneratedTerminal
/-! # One public-input nominating machine for the complete repeated game
The simulator receives the public key on its ordinary input. The same compiled
machine handles every generated key; its transcript draws are private coins. -/
namespace Foundations.IDPublicNomination
open SigabaNeo Cslib IDHostCircuit IDNormalizedPorts IDSessionKernel
noncomputable def machine (k : Config) (A : Machine 4) (M : Machine) :=
  IDPublicPost.machine ⟨IDGeneratedTerminal.machine k A M,IDNamedClient.processor k,k.h⟩
theorem execution {τ : Type} (k : Config) (A : Machine 4) (M : Machine) (time : A.time≤k.T) (vk : W)
    (key : vk.length≤k.keySize) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws k.p k.I k.h vk keep g) (o : O τ k.h) (t : τ)
    (budget : ∀ v∈(Probability.PMF.iid (M.run (IDRelayGame.input k.p vk)) A.time).support,
      (encodeTuple (List.ofFn v)).length≤k.U) :
    let x := IDRelayGame.input k.p vk
    (machine k A M).runWith (encoded o) x t=
      (Probability.PMF.iid (M.run x) A.time).bind (fun v =>
        (IDNamedClient.machine k A vk (List.ofFn v)).runWith (encoded o) x t) := by
  intro x
  have len : ∀ q t a,a∈(encoded o q t).support → a.1.length≤k.h := by
    intro q t a ha;obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha;simp
  rw [machine,IDPublicPost.run _ _ len]
  change ((IDGeneratedTerminal.machine k A M).runWith (encoded o) x t).bind _=_
  rw [IDGeneratedTerminal.sampled k A M time vk key keep g law o t budget,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro v hv
  rw [IDNamedClient.machine,IDPublicPost.run _ _ len]
  change _=((IDTerminalPorts.machine k A vk (List.ofFn v)).runWith (encoded o) x t).bind _
  rw [IDTerminalMachine.run k A time vk _ key (budget v hv) keep g law o x t]
theorem generated (p : ID.Params) (I : Impl ID.sig) (r h : ℕ) (A : Machine 4) (M : Machine)
    (keep : W → W → W) (g : W → W → W → W → Prop)
    (laws : ∀ k∈(ID.gen p I).support,IDDirectBridge.Laws p I h k.1 (keep k.1) (g k.1))
    (sim : ∀ k∈(ID.gen p I).support,M.run (IDRelayGame.input p k.1)=IDTranscript.transcript p I k.1 k.2) :
    let cfg := IDGeneratedSessions.config p I r h A
    (IDRepeatedHost.real r p I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome)=
      (ID.gen p I).bind (fun k => ((machine cfg A M).runWith
        (encoded (IDOriginalTranscript.fresh h)) (IDRelayGame.input p k.1) ()).map (fun a => !a.1.isEmpty)) := by
  intro cfg
  rw [IDGeneratedSessions.normalized p I r h A keep g laws]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have fit (v) (hv : v∈(Probability.PMF.iid (M.run (IDRelayGame.input p k.1)) A.time).support) :
      (encodeTuple (List.ofFn v)).length≤cfg.U := by
    rw [sim k hk] at hv
    exact IDNativeGame.bound cfg A k.1 k.2 _ ((PMF.mem_support_map_iff ..).mpr ⟨v,hv,rfl⟩)
  have eq := execution cfg A M (Nat.le_refl _) k.1 (IDGeneratedSessions.fits _ _ _ hk)
    (keep k.1) (g k.1) (laws k hk) (IDOriginalTranscript.fresh h) () fit
  change (machine cfg A M).runWith (encoded (IDOriginalTranscript.fresh h)) (IDRelayGame.input p k.1) ()=_ at eq
  rw [eq,PMF.map_bind,IDNativeGame.views,PMF.bind_map]
  simp only [cfg,IDGeneratedSessions.config,sim k hk,Function.comp_def]
end Foundations.IDPublicNomination
