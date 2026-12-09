import Definitions.Def_Foundations_SigmaParsedReplay

namespace Foundations.SigmaParsedReplay
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout ShamirRoot RSAHashWires RSAHashStages
open SigmaAdaptiveSchedule (Config saved)
open SigmaAdaptiveOnline (flags records)

theorem _root_.solution (c : Config) (coins : List Bool) (v : Fin c.i.B → C c.h) (f : Fin c.i.B → Bool)
    (r : Fin c.i.B → List Bool) (rest : List Bool) (cg : coins.length=c.i.g) (vn : c.i.B*c.h=c.i.n)
    (out : (evaluate c.A c.x coins v).1=flags f++records c r++rest)
    (sz : ∀ j,(r j).length=c.i.record) (pos : 0<c.i.B) :
    let xs := List.ofFn fun j => SigmaAdaptiveHandoff.rowOf c.i c.A c.x coins v j (f j) (r j)
    (machine c).run (encodeTuple [coins,full v])=
      (SigmaReplayLoop.iterate (SigmaReplayLoop.step (SigmaAdaptiveQueue.slot c.i) c.i.a (SigmaAdaptiveQueue.kernel c.i)) c.i.K
        (SigmaSessionQueue.load c.i.B (SigmaAdaptiveQueue.slot c.i) c.i.a (SigmaSessionInitTape.selected xs))).map SigmaReplayQueue.pack := by
  apply Foundations.SigmaParsedReplay.run <;> assumption

end Foundations.SigmaParsedReplay
