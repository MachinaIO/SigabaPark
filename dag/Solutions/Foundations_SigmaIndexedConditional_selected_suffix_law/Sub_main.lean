import Definitions.Def_Foundations_SigmaIndexedConditional

namespace Foundations.SigmaIndexedConditional
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout SigmaQueueShadow
open SigmaAdaptiveSchedule (Config)
open SigmaAdaptiveOnline (flags)

theorem _root_.solution (c : Config) (r : ℕ) (bits : Word) (v : Fin c.i.B → C c.h) (z : Fin c.i.B → C r)
    (j : Fin c.i.B) (k : ℕ) (bg : bits.length=c.i.g) (vn : c.i.B*c.h=c.i.n)
    (rw : c.i.record=c.i.B+(c.h+r)) (found : SigmaAdaptiveStop.stop c.A c.x bits v j=some k) :
    let row := SigmaIndexedRows.row v z j
    let job := (SigmaAdaptiveHandoff.rowOf c.i c.A c.x bits v j true row).2
    SigmaQueueConditional.hit c.i job=(uniformWord c.i.g).bind fun b => (uniformWord c.i.n).bind fun d =>
      SigmaQueueConditional.raw c.i (encodeTuple [SigmaAdaptiveSplice.tapes c.i.g c.i.n
        (bits.take k) (SigmaAdaptiveStop.prior v j) b d,row]) := by
  apply Foundations.SigmaIndexedConditional.marked <;> first | assumption

end Foundations.SigmaIndexedConditional
