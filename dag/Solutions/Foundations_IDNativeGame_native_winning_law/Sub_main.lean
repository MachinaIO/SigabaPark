import Definitions.Def_Foundations_IDNativeGame

open SigabaNeo Cslib Foundations Foundations.IDHostCircuit Foundations.IDNativeGame Foundations.IDOriginalTranscript Foundations.IDNormalizedPorts

/-- The honest experiment supplies the transcript bank; its maximum serialized size follows from the honest algorithm clocks. An accepting slot exists exactly when the one-channel tape machine returns a nonempty nomination. -/
theorem solution (k : Config) (A : Machine 4) (time : A.time≤k.T) (vk sk : W) (key : vk.length≤k.keySize)
    (space : A.time*(2*IDHonestReply.limit k.I+1)≤k.U) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws k.p k.I k.h vk keep g) (x : W) :
    ((A.runWith (IDRepeatedHost.host k.p k.I vk sk) x (IDRepeatedHost.initial k.r)).map
      (fun a => (IDRepeatedHost.winner a.2.2).isSome))=
      (views k A vk sk).bind (fun ts => ((IDNamedClient.machine k A vk ts).runWith
        (IDSessionKernel.encoded (fresh k.h)) x ()).map (fun a => !a.1.isEmpty)) := by
  exact wins k A time vk sk key space keep g law x
