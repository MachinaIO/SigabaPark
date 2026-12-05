import Definitions.Def_Foundations_IDNormalHost

open SigabaNeo Cslib Foundations Foundations.IDNormalHost Foundations.IDNamedFork

/-- Exact four-channel repeated identification normalization for every native attacker. -/
theorem solution {r h : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W)
    (good : W → W → W → Prop) (laws : IDDirectBridge.Laws p I h vk keep good) (A : Machine 4) (input : W) :
    A.runWith (IDRepeatedHost.host p I vk sk) input (IDRepeatedHost.initial r)=
      (A.runWith (handler (IDTranscript.transcript p I vk sk) good) input (empty r h)).map
        (fun a => (a.1,project keep a.2)) := by
  exact normalization p I vk sk keep good laws A input
