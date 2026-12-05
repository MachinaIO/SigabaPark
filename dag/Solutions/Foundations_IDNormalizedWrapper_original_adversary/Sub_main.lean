import Definitions.Def_Foundations_IDNormalizedWrapper

open SigabaNeo Cslib Foundations Foundations.IDNormalizedWrapper Foundations.IDNormalizedPorts Foundations.IDHostCircuit Foundations.IDSessionKernel

/-- The hidden bank, transcript tail and chronology persist across every request. The whole execution preserves the external host state and the adversary's native output, including exhaustion of the original machine clock. -/
theorem solution {τ : Type} (k : Config) (A : Machine 4) (time : A.time≤k.T) (vk : W) (ts : List W)
    (key : vk.length≤k.keySize) (supply : (encodeTuple ts).length≤k.U) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws k.p k.I k.h vk keep g) (o : O τ k.h) (x : W) (t : τ) :
    (machine k A vk ts).runWith (encoded o) x t =
      (A.runWith (joint o g) x (IDSessionResume.initial k.r k.h ts,t)).map (fun a => (a.1,a.2.2)) := by
  exact IDNormalizedWrapper.run k A time vk ts key supply keep g law o x t
