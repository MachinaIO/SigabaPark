import Definitions.Def_Foundations_SigmaAdaptiveNominated

namespace Foundations.SigmaAdaptiveNominated
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout RSAHashStages RSAHashWires ShamirRoot
open SigmaAdaptiveSchedule (Config saved)
open SigmaAdaptiveOnline (flags records)
open SigmaAdaptiveQueue (slot kernel)
open SigmaAdaptiveHandoff (rowOf)
open SigmaSessionInitTape (selected)

theorem _root_.solution (c : Config) (coins : List Bool) (v : Fin c.i.B → C c.h) (f : Fin c.i.B → Bool)
    (r : Fin c.i.B → List Bool) (rest : List Bool) (cg : coins.length=c.i.g) (vn : c.i.B*c.h=c.i.n)
    (out : (evaluate c.A c.x coins v).1=flags f++rest)
    (sz : ∀ j,(r j).length=c.i.record) (pos : 0 < c.i.B) :
    let xs := List.ofFn fun j => rowOf c.i c.A c.x coins v j (f j) (r j)
    (machine c).run (encodeTuple [coins,full v,records c r])=
      (SigmaReplayLoop.iterate (SigmaReplayLoop.step (slot c.i) c.i.a (kernel c.i)) c.i.K
        (SigmaSessionQueue.load c.i.B (slot c.i) c.i.a (selected xs))).map SigmaReplayQueue.pack := by
  apply run <;> assumption

end Foundations.SigmaAdaptiveNominated
