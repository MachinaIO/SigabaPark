import Definitions.Def_Foundations_IDTerminalState

open SigabaNeo Cslib Foundations Foundations.IDHostCircuit Foundations.IDTerminalState Foundations.IDNormalizedPorts Foundations.IDSessionKernel

/-- The fifth request is issued even if the original adversary consumes its clock. The public response bound uses only the original clock and transcript budget. -/
theorem solution {τ : Type} (k : Config) (A : Machine 4) (time : A.time≤k.T) (o : O τ k.h) (g : W → W → W → Prop)
    (x : W) (ts : List W) (supply : (encodeTuple ts).length≤k.U) (t : τ) :
    (driver A (IDRegisterWidth.cap k.r k.h k.T k.U)).runWith (host k o g) x (IDSessionResume.initial k.r k.h ts,t)=
      (A.runWith (joint o g) x (IDSessionResume.initial k.r k.h ts,t)).map (fun a => (IDResumeRegisters.word a.2.1,a.2)) := by
  exact IDTerminalState.run k A time o g x ts supply t
