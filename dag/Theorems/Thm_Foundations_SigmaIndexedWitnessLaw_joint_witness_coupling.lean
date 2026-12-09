import Definitions.Def_Foundations_SigmaIndexedWitnessLaw

namespace Foundations.SigmaIndexedWitnessLaw
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout SigmaQueueShadow
open SigmaAdaptiveSchedule (Config)
open SigmaAdaptiveOnline (flags)

theorem joint_witness_coupling (c : Config) (r : ℕ) (bits rest : Word) (v : Fin c.i.B → C c.h) (z : Fin c.i.B → C r)
    (f : Fin c.i.B → Bool) (rw : c.i.record=c.i.B+(c.h+r)) (bg : bits.length=c.i.g) (vn : c.i.B*c.h=c.i.n)
    (out : (evaluate c.A c.x bits v).1=flags f++full z++rest) (pos : 0<c.i.B)
    (witness : Word → PMF Bool) (hit : ∀ j,(entry c bits v z f j).1=true →
      SigmaQueueConditional.hit c.i (entry c bits v z f j).2=witness (entry c bits v z f j).2) :
    ((SigmaIndexedReplay.machine c r).run (encodeTuple [bits,full v])).map SigmaQueueConditional.unpack=
      loop (SigmaAdaptiveQueue.slot c.i) witness c.i.K (pending (SigmaIndexedConditional.initial c bits v z f)) := by
  apply Foundations.SigmaIndexedWitnessLaw.coupled <;> assumption

end Foundations.SigmaIndexedWitnessLaw
