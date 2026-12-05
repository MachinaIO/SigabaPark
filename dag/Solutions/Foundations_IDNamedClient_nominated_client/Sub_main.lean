import Definitions.Def_Foundations_IDNamedClient

open SigabaNeo Cslib Foundations Foundations.IDNamedClient Foundations.IDNormalizedPorts Foundations.IDHostCircuit Foundations.IDSessionKernel

/-- A single one-channel machine runs the original attacker to completion, collects its register word and returns the chronological slot and accepting response. -/
theorem solution {τ : Type} (k : Config) (A : Machine 4) (time : A.time≤k.T) (vk : W) (ts : List W)
    (key : vk.length≤k.keySize) (supply : (encodeTuple ts).length≤k.U) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws k.p k.I k.h vk keep g) (o : O τ k.h) (x : W) (t : τ) :
    (machine k A vk ts).runWith (encoded o) x t=
      (A.runWith (joint o g) x (IDSessionResume.initial k.r k.h ts,t)).map
        (fun a => (IDChronologicalNomination.value (IDResumeRegisters.word a.2.1) k.r,a.2.2)) := by
  exact IDNamedClient.run k A time vk ts key supply keep g law o x t
