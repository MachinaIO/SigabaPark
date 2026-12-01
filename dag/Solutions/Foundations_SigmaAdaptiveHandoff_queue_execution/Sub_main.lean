import Definitions.Def_Foundations_SigmaAdaptiveHandoff

namespace Foundations.SigmaAdaptiveHandoff
open SigabaNeo Cslib IDNamedFork SigmaAdaptiveStop SigmaAdaptiveQueue SigmaSessionInitTape SigmaReplayTapeLayout

theorem _root_.solution {h : ℕ} (i : Config) (A : Machine 1) (x coins : W) (v : Fin i.B → C h) (flags : Fin i.B → Bool)
    (records : Fin i.B → W) (positive : 0 < i.B) (cg : coins.length=i.g) (nw : i.B*h=i.n) (sizes : ∀ j,(records j).length=i.record) :
    let xs := List.ofFn fun j => rowOf i A x coins v j (flags j) (records j)
    (driver i).run (inp xs)=
      (SigmaReplayLoop.iterate (SigmaReplayLoop.step (slot i) i.a (kernel i)) i.K
        (SigmaSessionQueue.load i.B (slot i) i.a (selected xs))).map SigmaReplayQueue.pack := by
  apply run <;> assumption

end Foundations.SigmaAdaptiveHandoff
