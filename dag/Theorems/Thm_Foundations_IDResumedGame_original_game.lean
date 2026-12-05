import Definitions.Def_Foundations_IDResumedGame

open SigabaNeo Cslib Foundations Foundations.IDResumedGame Foundations.IDNamedFork Foundations.IDNormalHost Foundations.IDSingleChallenge

/-- Whole-run coupling to the real four-channel experiment -/
theorem Foundations.IDResumedGame.original_game {r h : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W)
    (g : W → W → W → Prop) (laws : IDDirectBridge.Laws p I h vk keep g) (A : Machine 4) (x : W) :
    A.runWith (IDRepeatedHost.host p I vk sk) x (IDRepeatedHost.initial r)=
      (((Probability.PMF.iid (IDTranscript.transcript p I vk sk) A.time).map List.ofFn).bind fun ts =>
        (uniformWord A.time).bind fun bits =>
          (OracleComp.interpret (fresh h) (IDSessionRun.client (r:=r) A x bits ts g)).map
            fun a => (a.1, project keep a.2.1.1)) := by
  sorry
