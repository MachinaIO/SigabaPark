import Definitions.Def_Foundations_IDSingleChallenge

open SigabaNeo Cslib Foundations Foundations.IDSingleChallenge Foundations.IDNormalHost
open Foundations.IDNamedFork (W)

/-- For every four-channel attacker, fixed private bits and transcript samples yield a pure client with one commitment-query channel. -/
theorem solution {r h : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W)
    (good : W → W → W → Prop) (laws : IDDirectBridge.Laws p I h vk keep good) (A : Machine 4) (x : W) :
    A.runWith (IDRepeatedHost.host p I vk sk) x (IDRepeatedHost.initial r)=
      (((Probability.PMF.iid (IDTranscript.transcript p I vk sk) A.time).map List.ofFn).bind fun ts =>
        (uniformWord A.time).bind fun bits =>
          (OracleComp.interpret (fresh h) (program (r:=r) A x bits ts good)).map fun a => (a.1,a.2.1)).map
        (fun a => (a.1,project keep a.2)) := by
  exact IDSingleChallenge.complete p I vk sk keep good laws A x
