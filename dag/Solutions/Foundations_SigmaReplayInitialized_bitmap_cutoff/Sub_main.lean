import Definitions.Def_Foundations_SigmaReplayInitialized

open Foundations Foundations.SigmaReplayInitialized
open SigabaNeo Cslib SigmaReplaySelectedKernel SigmaReplayTapeLayout SigmaReplayJobPreparation SigmaReplaySelectedQueue
open SigmaReplayQueue SigmaReplayLoop SigmaReplayCutoff SigmaSchedule MerkleBounds


theorem solution (x : Config) (coins : Word) (g : x.g=x.B+coins.length) (n : x.n=x.B*x.h)
    (jl : x.j=2*(x.g+x.n)+4) (cap : x.g≤x.cap ∧ x.n≤x.cap ∧ x.h≤x.cap)
    (R : Recorder x (layout x coins g n jl cap)) (positive : 0<x.B) (budget : x.clock≤2^x.h) :
    avg (fun t => (x.clock*mean ((machine x coins.length).run (packet coins R.selected t))
      (fun w => busy (decode (encodeTuple [w])))).toReal) ≤ 2*x.B := by
  exact Foundations.SigmaReplayInitialized.timeout x coins g n jl cap R positive budget
