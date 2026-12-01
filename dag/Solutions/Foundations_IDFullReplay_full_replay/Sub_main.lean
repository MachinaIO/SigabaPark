import Definitions.Def_Foundations_IDFullReplay

open SigabaNeo Cslib Foundations Foundations.IDFullReplay Foundations.IDNormalHost Foundations.IDNamedFork

/-- Presampling transcripts and saved private bits preserves the complete four-channel native experiment. -/
theorem solution {r h : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W)
    (good : W → W → W → Prop) (laws : IDDirectBridge.Laws p I h vk keep good) (A : Machine 4) (x : W) :
    A.runWith (IDRepeatedHost.host p I vk sk) x (IDRepeatedHost.initial r)=
      (prepared (h:=h) A x (IDTranscript.transcript p I vk sk) good).map (fun a => (a.1,project keep a.2)) := by
  exact IDFullReplay.full p I vk sk keep good laws A x
