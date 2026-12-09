import Definitions.Def_Foundations_IDLiveProvenance
import Definitions.Def_Foundations_IDHonestReply
/-! # Winning probability of the original adversary after native normalization
The honest experiment supplies the transcript bank; its maximum serialized
size follows from the honest algorithm clocks. An accepting slot exists
exactly when the one-channel tape machine returns a nonempty nomination. -/
namespace Foundations.IDNativeGame
open SigabaNeo Cslib IDHostCircuit IDNormalizedPorts IDOriginalTranscript
noncomputable def views (k : Config) (A : Machine 4) (vk sk : W) :=
  (Probability.PMF.iid (IDTranscript.transcript k.p k.I vk sk) A.time).map List.ofFn
theorem bound (k : Config) (A : Machine 4) (vk sk : W) (ts : List W) (h : ts∈(views k A vk sk).support) :
    (encodeTuple ts).length≤A.time*(2*IDHonestReply.limit k.I+1) := by
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  have fit (w : W) (hw : w∈List.ofFn v) : w.length≤IDHonestReply.limit k.I := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact IDHonestReply.transcript k.p k.I vk sk _ ((Probability.PMF.mem_support_iid_iff _ _).mp hv j)
  simpa using IDRegisterWidth.frames _ _ fit
theorem wins (k : Config) (A : Machine 4) (time : A.time≤k.T) (vk sk : W) (key : vk.length≤k.keySize)
    (space : A.time*(2*IDHonestReply.limit k.I+1)≤k.U) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws k.p k.I k.h vk keep g) (x : W) :
    ((A.runWith (IDRepeatedHost.host k.p k.I vk sk) x (IDRepeatedHost.initial k.r)).map
      (fun a => (IDRepeatedHost.winner a.2.2).isSome))=
      (views k A vk sk).bind (fun ts => ((IDNamedClient.machine k A vk ts).runWith
        (IDSessionKernel.encoded (fresh k.h)) x ()).map (fun a => !a.1.isEmpty)) := by
  rw [IDOriginalTranscript.real k.p k.I vk sk keep g law A x,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro ts ht
  have sup := (bound k A vk sk ts ht).trans space
  rw [IDNamedClient.run k A time vk ts key sup keep g law,PMF.map_comp,PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro a ha
  have ok := IDLiveProvenance.reachable g (fresh k.h) A x ts () a ha
  have count := (IDTerminalState.reachable k A time (fresh k.h) g x ts sup () a ha).count
  have e := IDNamedOutput.exact_output keep a.2.1 (by omega)
  have win := IDLiveProvenance.winner keep g a.2.1 ok
  simp only [Function.comp_apply,e]
  cases v : (IDRepeatedHost.winner (IDNormalHost.project keep a.2.1.1.1).2).isSome <;>
    cases z : IDNamedOutput.pick keep a.2.1 <;> simp_all
end Foundations.IDNativeGame
