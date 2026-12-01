import Definitions.Def_Foundations_IDOriginalTranscript

open SigabaNeo Cslib Foundations Foundations.IDOriginalTranscript Foundations.IDHostCircuit Foundations.IDSessionKernel

/-- An arbitrary stateful challenger may be used with the free chronological client. With fresh independent challenges and honest presampled transcripts, projecting the final registers gives the original native identification game. -/
theorem solution {r h : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws p I h vk keep g) (A : Machine 4) (x : W) :
    A.runWith (IDRepeatedHost.host p I vk sk) x (IDRepeatedHost.initial r)=
      (((Probability.PMF.iid (IDTranscript.transcript p I vk sk) A.time).map List.ofFn).bind fun ts =>
        (A.runWith (joint (fresh h) g) x (IDSessionResume.initial r h ts,())).map
          (fun a => (a.1,IDNormalHost.project keep a.2.1.1.1))) := by
  exact IDOriginalTranscript.real p I vk sk keep g law A x
