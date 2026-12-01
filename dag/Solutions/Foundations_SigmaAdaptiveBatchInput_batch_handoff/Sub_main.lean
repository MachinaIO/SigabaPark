import Definitions.Def_Foundations_SigmaAdaptiveBatchInput

namespace Foundations.SigmaAdaptiveBatchInput
open SigabaNeo SigabaNeo.Tape Cslib IDNamedFork SigmaReplayTapeLayout SigmaAdaptiveStop
open SigmaAdaptiveQueue SigmaAdaptiveBatchLaw SigmaAdaptiveHandoff SigmaSessionInitTape

theorem _root_.solution (i : Config) {h : ℕ} (N : ℕ) (A : Machine 1) (x coins : List Bool) (v : Fin i.B → C h)
    (flags : Fin i.B → Bool) (records : Fin i.B → List Bool) (cg : coins.length=i.g) (vn : i.B*h=i.n)
    (sz : ∀ j,(records j).length=i.record) (fit : (encodeTuple (fields (packet i A x coins v flags records))).length≤N)
    (pos : 0 < i.B) :
    let xs := List.ofFn fun j => rowOf i A x coins v j (flags j) (records j)
    (SigmaAdaptiveBatch.machine i N h).run (encodeTuple (fields (packet i A x coins v flags records)))=
      (SigmaReplayLoop.iterate (SigmaReplayLoop.step (slot i) i.a (kernel i)) i.K
        (SigmaSessionQueue.load i.B (slot i) i.a (selected xs))).map SigmaReplayQueue.pack := by
  apply run <;> assumption

end Foundations.SigmaAdaptiveBatchInput
