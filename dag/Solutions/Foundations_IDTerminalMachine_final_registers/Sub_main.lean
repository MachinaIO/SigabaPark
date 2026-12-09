import Definitions.Def_Foundations_IDTerminalMachine

open SigabaNeo Cslib Foundations Foundations.IDHostCircuit Foundations.IDTerminalPorts Foundations.IDNormalizedPorts Foundations.IDSessionKernel

/-- The returned word contains the final phase, all slots, the rest of the transcript stream and the chronological commitment/challenge list. -/
theorem solution {τ : Type} (k : Config) (A : Machine 4) (time : A.time≤k.T) (vk : W) (ts : List W)
    (key : vk.length≤k.keySize) (supply : (encodeTuple ts).length≤k.U) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws k.p k.I k.h vk keep g) (o : O τ k.h) (x : W) (t : τ) :
    (machine k A vk ts).runWith (encoded o) x t=
      (A.runWith (joint o g) x (IDSessionResume.initial k.r k.h ts,t)).map (fun a => (IDResumeRegisters.word a.2.1,a.2.2)) := by
  exact IDTerminalMachine.run k A time vk ts key supply keep g law o x t
