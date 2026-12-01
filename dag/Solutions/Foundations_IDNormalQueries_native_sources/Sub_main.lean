import Definitions.Def_Foundations_IDNormalQueries

open SigabaNeo Cslib Foundations Foundations.IDNormalQueries Foundations.IDNamedFork Foundations.IDNormalHost

/-- Every native four-channel run is simulated with independent transcript draws and one challenge per newly opened slot. -/
theorem solution {r h : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W)
    (good : W → W → W → Prop) (laws : IDDirectBridge.Laws p I h vk keep good) (A : Machine 4) (x : W) :
    A.runWith (IDRepeatedHost.host p I vk sk) x (IDRepeatedHost.initial r)=
      (A.runWith (fun q s => OracleComp.interpret (source h (IDTranscript.transcript p I vk sk)) (step good q s))
        x (empty r h)).map (fun a => (a.1,project keep a.2)) := by
  exact IDNormalQueries.native p I vk sk keep good laws A x
