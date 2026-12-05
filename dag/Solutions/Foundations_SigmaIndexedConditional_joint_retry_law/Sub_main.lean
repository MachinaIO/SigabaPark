import Definitions.Def_Foundations_SigmaIndexedConditional

namespace Foundations.SigmaIndexedConditional
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout SigmaQueueShadow
open SigmaAdaptiveSchedule (Config)
open SigmaAdaptiveOnline (flags)

theorem _root_.solution (c : Config) (r : ℕ) (bits rest : Word) (v : Fin c.i.B → C c.h)
    (z : Fin c.i.B → C r) (f : Fin c.i.B → Bool) (rw : c.i.record=c.i.B+(c.h+r)) (bg : bits.length=c.i.g)
    (vn : c.i.B*c.h=c.i.n) (out : (evaluate c.A c.x bits v).1=flags f++full z++rest) (pos : 0<c.i.B) :
    ((SigmaIndexedReplay.machine c r).run (encodeTuple [bits,full v])).map SigmaQueueConditional.unpack=
      loop (SigmaAdaptiveQueue.slot c.i) (SigmaQueueConditional.hit c.i) c.i.K (pending (initial c bits v z f)) := by
  apply Foundations.SigmaIndexedConditional.physical <;> assumption

end Foundations.SigmaIndexedConditional
