import Definitions.Def_Foundations_SigmaQueueShadow

/-! Recover the physical distribution of pending jobs on every tape at the
end of the single global clock, retaining arbitrary correlations among the
original nominations. Each hit law is induced by an actual backend run. -/
namespace Foundations.SigmaQueueConditional
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout SigmaQueueShadow
open SigmaAdaptiveSchedule (Config)
open SigmaAdaptiveOnline (flags)
noncomputable def hit (i : SigmaAdaptiveQueue.Config) (w : Word) :=
  (SigmaAdaptiveQueue.kernel i w).map Prod.fst
noncomputable def raw (i : SigmaAdaptiveQueue.Config) (w : Word) :=
  (i.solver.run w).map (fun z => (SigmaReplayFixedWidth.norm (i.a+1) z).headD false)
theorem splice (i : SigmaAdaptiveQueue.Config) (b p r : Word) (bg : b.length ≤ i.g) (pn : p.length ≤ i.n) (hr : r.length=i.record) :
    hit i (SigmaAdaptiveQueue.packet i b p r)=(uniformWord i.g).bind fun c => (uniformWord i.n).bind fun d =>
      raw i (encodeTuple [SigmaAdaptiveSplice.tapes i.g i.n b p c d,r]) := by
  simp only [hit,SigmaAdaptiveQueue.kernel,SigmaAdaptiveQueue.trial,Machine.run_andThenLin,
    SigmaAdaptiveQueue.sample_run i b p r bg pn hr,PMF.map_comp,PMF.map_bind,PMF.bind_bind,PMF.bind_map]
  simp only [SigmaAdaptiveQueue.finish,SigmaReplayFixedWidth.run,raw,PMF.map_comp,Function.comp_def,SigmaReplayClosedQueue.read]
def initial (c : Config) (bits : Word) (v : Fin c.i.B → C c.h) {r : ℕ}
    (z : Fin c.i.B → C r) (f : Fin c.i.B → Bool) :=
  let rows := List.ofFn fun j => SigmaAdaptiveHandoff.rowOf c.i c.A c.x bits v j (f j) (SigmaOriginalRows.row v z j)
  SigmaSessionQueue.load c.i.B (SigmaAdaptiveQueue.slot c.i) c.i.a (SigmaSessionInitTape.selected rows)
noncomputable def unpack (w : Word) := pending (SigmaReplayLoop.decode (encodeTuple [w]))
theorem physical (c : Config) (r : ℕ) (bits rest : Word) (v : Fin c.i.B → C c.h)
    (z : Fin c.i.B → C r) (f : Fin c.i.B → Bool) (rw : c.i.record=c.h+r) (bg : bits.length=c.i.g)
    (vn : c.i.B*c.h=c.i.n) (out : (evaluate c.A c.x bits v).1=flags f++full z++rest) (pos : 0<c.i.B) :
    ((SigmaOriginalReplay.machine c r).run (encodeTuple [bits,full v])).map unpack=
      loop (SigmaAdaptiveQueue.slot c.i) (hit c.i) c.i.K (pending (initial c bits v z f)) := by
  rw [SigmaOriginalReplay.run c r bits rest v z f rw bg vn out pos,PMF.map_comp]
  have eq (s : SigmaReplayQueue.State) : unpack (SigmaReplayQueue.pack s)=pending s :=
    congrArg pending (SigmaReplayLoop.decode_framed s)
  have funEq : unpack ∘ SigmaReplayQueue.pack=pending := funext eq
  rw [funEq]
  exact project _ _ _ _ _
end Foundations.SigmaQueueConditional
