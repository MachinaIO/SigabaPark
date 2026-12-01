import Definitions.Def_Foundations_SigmaAdaptiveOnline

namespace Foundations.SigmaAdaptiveOnline
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout
open SigmaAdaptiveSchedule (Config saved sizes)
open SigmaAdaptiveBatchInput (cols packet recBits)
open SigmaAdaptiveQueue (slot kernel)
open SigmaAdaptiveHandoff (rowOf)
open SigmaSessionInitTape (selected)

theorem _root_.solution (c : Config) (coins : List Bool) (v : Fin c.i.B → C c.h) (f : Fin c.i.B → Bool)
    (r : Fin c.i.B → List Bool) (cg : coins.length=c.i.g) (vn : c.i.B*c.h=c.i.n)
    (sz : ∀ j,(r j).length=c.i.record) (pos : 0 < c.i.B) :
    let xs := List.ofFn fun j => rowOf c.i c.A c.x coins v j (f j) (r j)
    (machine c).run (encodeTuple (saved coins (full v) (flags f) (records c r)))=
      (SigmaReplayLoop.iterate (SigmaReplayLoop.step (slot c.i) c.i.a (kernel c.i)) c.i.K
        (SigmaSessionQueue.load c.i.B (slot c.i) c.i.a (selected xs))).map SigmaReplayQueue.pack := by
  apply run <;> assumption

end Foundations.SigmaAdaptiveOnline
