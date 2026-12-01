import Definitions.Def_Foundations_SigmaIndexedReplay
import Definitions.Def_Foundations_SigmaQueueConditional

namespace Foundations.SigmaIndexedConditional
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout SigmaQueueShadow
open SigmaAdaptiveSchedule (Config)
open SigmaAdaptiveOnline (flags)
def initial (c : Config) (bits : Word) (v : Fin c.i.B → C c.h) {r : ℕ}
    (z : Fin c.i.B → C r) (f : Fin c.i.B → Bool) :=
  let rows := List.ofFn fun j => SigmaAdaptiveHandoff.rowOf c.i c.A c.x bits v j (f j) (SigmaIndexedRows.row v z j)
  SigmaSessionQueue.load c.i.B (SigmaAdaptiveQueue.slot c.i) c.i.a (SigmaSessionInitTape.selected rows)
theorem physical (c : Config) (r : ℕ) (bits rest : Word) (v : Fin c.i.B → C c.h)
    (z : Fin c.i.B → C r) (f : Fin c.i.B → Bool) (rw : c.i.record=c.i.B+(c.h+r)) (bg : bits.length=c.i.g)
    (vn : c.i.B*c.h=c.i.n) (out : (evaluate c.A c.x bits v).1=flags f++full z++rest) (pos : 0<c.i.B) :
    ((SigmaIndexedReplay.machine c r).run (encodeTuple [bits,full v])).map SigmaQueueConditional.unpack=
      loop (SigmaAdaptiveQueue.slot c.i) (SigmaQueueConditional.hit c.i) c.i.K (pending (initial c bits v z f)) := by
  rw [SigmaIndexedReplay.run c r bits rest v z f rw bg vn out pos,PMF.map_comp]
  have eq : SigmaQueueConditional.unpack ∘ SigmaReplayQueue.pack=pending :=
    funext (fun s => congrArg pending (SigmaReplayLoop.decode_framed s))
  rw [eq]
  exact project _ _ _ _ _
theorem marked (c : Config) (r : ℕ) (bits : Word) (v : Fin c.i.B → C c.h) (z : Fin c.i.B → C r)
    (j : Fin c.i.B) (k : ℕ) (bg : bits.length=c.i.g) (vn : c.i.B*c.h=c.i.n)
    (rw : c.i.record=c.i.B+(c.h+r)) (found : SigmaAdaptiveStop.stop c.A c.x bits v j=some k) :
    let row := SigmaIndexedRows.row v z j
    let job := (SigmaAdaptiveHandoff.rowOf c.i c.A c.x bits v j true row).2
    SigmaQueueConditional.hit c.i job=(uniformWord c.i.g).bind fun b => (uniformWord c.i.n).bind fun d =>
      SigmaQueueConditional.raw c.i (encodeTuple [SigmaAdaptiveSplice.tapes c.i.g c.i.n
        (bits.take k) (SigmaAdaptiveStop.prior v j) b d,row]) := by
  intro row job
  have sz : row.length=c.i.record := by simp [row,SigmaIndexedRows.row,SigmaOriginalRows.row,selector,rw]
  have sample := SigmaAdaptiveHandoff.selected_run c.i c.A c.x bits v j true row k bg vn sz found
  simp only [SigmaQueueConditional.hit,SigmaAdaptiveQueue.kernel,SigmaAdaptiveQueue.trial,Machine.run_andThenLin,
    job,sample,PMF.map_comp,PMF.map_bind,PMF.bind_bind,PMF.bind_map]
  simp only [SigmaAdaptiveQueue.finish,SigmaReplayFixedWidth.run,SigmaQueueConditional.raw,PMF.map_comp,Function.comp_def,SigmaReplayClosedQueue.read]
end Foundations.SigmaIndexedConditional
