import Definitions.Def_Foundations_IDPublicPostCost
import Definitions.Def_Foundations_IDChronologicalNomination
/-! # Native nomination by the original four-channel adversary
A single one-channel machine runs the original attacker to completion, collects
its register word and returns the chronological slot and accepting response. -/
namespace Foundations.IDNamedClient
open SigabaNeo Cslib MerkleBounds IDNormalizedPorts IDTerminalPorts IDHostCircuit IDSessionKernel
noncomputable def processor (k : Config) := (IDChronologicalNomination.nominate.gate ⟨room k,k.r⟩).M
noncomputable def machine (k : Config) (A : Machine 4) (vk : W) (ts : List W) :=
  IDPublicPost.machine ⟨IDTerminalPorts.machine k A vk ts,processor k,k.h⟩
attribute [local irreducible] IDTerminalPorts.machine IDPublicPost.machine IDChronologicalNomination.nominate
private theorem combine {S τ : Type} (a : Machine 1) (p : Machine) (h : ℕ) (o : Fin 1 × W → StateT τ PMF W)
    (wide : ∀ q t v,v∈(o q t).support → v.1.length≤h) (x : W) (t : τ) (D : PMF S)
    (state name : S → W) (ext : S → τ)
    (run : a.runWith o x t=D.map (fun v => (state v,ext v)))
    (post : ∀ v∈D.support,p.run (state v)=PMF.pure (name v)) :
    (IDPublicPost.machine ⟨a,p,h⟩).runWith o x t=D.map (fun v => (name v,ext v)) := by
  rw [IDPublicPost.run ⟨a,p,h⟩ o wide x t]
  change (a.runWith o x t).bind _=_
  rw [run,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro v hv
  simp only [Function.comp_apply,post v hv,PMF.pure_map]
theorem run {τ : Type} (k : Config) (A : Machine 4) (time : A.time≤k.T) (vk : W) (ts : List W)
    (key : vk.length≤k.keySize) (supply : (encodeTuple ts).length≤k.U) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws k.p k.I k.h vk keep g) (o : O τ k.h) (x : W) (t : τ) :
    (machine k A vk ts).runWith (encoded o) x t=
      (A.runWith (joint o g) x (IDSessionResume.initial k.r k.h ts,t)).map
        (fun a => (IDChronologicalNomination.value (IDResumeRegisters.word a.2.1) k.r,a.2.2)) := by
  have bound : ∀ q u a,a∈(encoded o q u).support → a.1.length≤k.h := by
    intro q u a ha;obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha;simp
  exact combine (IDTerminalPorts.machine k A vk ts) (processor k) k.h (encoded o) bound x t
    (A.runWith (joint o g) x (IDSessionResume.initial k.r k.h ts,t)) (fun a => IDResumeRegisters.word a.2.1)
    (fun a => IDChronologicalNomination.value (IDResumeRegisters.word a.2.1) k.r) (fun a => a.2.2)
    (IDTerminalMachine.run k A time vk ts key supply keep g law o x t)
    (fun a ha => IDChronologicalNomination.law ⟨room k,k.r⟩ _ (IDRegisterWidth.space k.T k.U _
      (IDTerminalState.reachable k A time o g x ts supply t a ha)))
theorem uniform : ∃ K d : ℕ,∀ i : IDNormalizedCost.Job,(machine i.k i.A i.vk i.ts).cost≤K*(IDNormalizedCost.size i+1)^d := by
  let z := IDNormalizedCost.size
  have a : Poly z (fun i => (IDTerminalPorts.machine i.k i.A i.vk i.ts).cost) := IDTerminalCost.uniform
  have r : Poly z (fun i => i.k.r) := linear (by intro i;unfold z IDNormalizedCost.size;omega)
  have h : Poly z (fun i => i.k.h) := linear (by intro i;unfold z IDNormalizedCost.size;omega)
  have n : Poly z (fun i => room i.k) := IDNormalizedCost.param.1.of_le (by intro i;unfold room stateSize;omega)
  obtain ⟨B,e,F⟩ := IDChronologicalNomination.nominate.cost
  have p : Poly z (fun i => (processor i.k).cost) := ((const B).mul (((n.add r).add (const 1)).pow e)).of_le
    (fun i => (IDChronologicalNomination.nominate.gate _).cost.trans (F ⟨room i.k,i.k.r⟩))
  obtain ⟨K,d,G⟩ := IDPublicPostCost.uniform
  exact ((const K).mul ((((a.add p).add h).add (const 1)).pow d)).of_le fun i =>
    G ⟨IDTerminalPorts.machine i.k i.A i.vk i.ts,processor i.k,i.k.h⟩
end Foundations.IDNamedClient
