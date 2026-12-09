import Definitions.Def_Foundations_SigmaOriginalReplay

namespace Foundations.SigmaOriginalReplay
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout ShamirRoot RSAHashWires RSAHashStages
open SigmaAdaptiveSchedule (Config saved)
open SigmaAdaptiveOnline (flags records)
open SigmaOriginalRows (row rearrange)

theorem _root_.solution (c : Config) (r : ℕ) (coins rest : List Bool) (v : Fin c.i.B → C c.h) (z : Fin c.i.B → C r)
    (f : Fin c.i.B → Bool) (rw : c.i.record=c.h+r) (cg : coins.length=c.i.g) (vn : c.i.B*c.h=c.i.n)
    (out : (evaluate c.A c.x coins v).1=flags f++full z++rest) (pos : 0<c.i.B) :
    let xs := List.ofFn fun j => SigmaAdaptiveHandoff.rowOf c.i c.A c.x coins v j (f j) (row v z j)
    (machine c r).run (encodeTuple [coins,full v])=
      (SigmaReplayLoop.iterate (SigmaReplayLoop.step (SigmaAdaptiveQueue.slot c.i) c.i.a (SigmaAdaptiveQueue.kernel c.i)) c.i.K
        (SigmaSessionQueue.load c.i.B (SigmaAdaptiveQueue.slot c.i) c.i.a (SigmaSessionInitTape.selected xs))).map SigmaReplayQueue.pack := by
  apply Foundations.SigmaOriginalReplay.run <;> assumption

end Foundations.SigmaOriginalReplay
