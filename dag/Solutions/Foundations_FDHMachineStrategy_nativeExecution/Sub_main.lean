import Definitions.Def_Foundations_FDHMachineStrategy

open Foundations SigabaNeo Cslib ROM FDHMachineStrategy

/-- Exact finite-coin replay in the eager ROM. The native forger and the adaptive reveal strategy have identical joint candidate and signature transcripts at the native clock. -/
theorem solution {I X Y : Type} (c : Codec I X Y) (A : Machine 2) (input : Word) (ys : I → Y) (v : I → X) :
    (A.runWith (host c ys v) input []).map (fun r => some (c.candidate r.1,r.2)) =
      (uniformWord A.time).map fun b => RevealInversion.run (strategy c A input b) ys (fun j => some (v j)) (A.time+1) [] := by
  exact FDHMachineStrategy.execution c A input ys v
