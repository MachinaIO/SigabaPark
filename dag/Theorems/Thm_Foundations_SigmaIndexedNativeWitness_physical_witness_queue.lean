import Definitions.Def_Foundations_SigmaIndexedNativeWitness

namespace Foundations.SigmaIndexedNativeWitness
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed IDNamedFork SigmaReplayTapeLayout
open SigmaQueueShadow
open SigmaAdaptiveSchedule (Config)
open SigmaIndexedWitnessLaw (entry)

theorem physical_witness_queue {R : Relation} (p : Params) (V : Interface) (br : Branch R p V) (sound : SpecialSound R p V.impl)
    (c : Config) (r : ℕ) (bits rest : Word) (v : Fin c.i.B → C c.h) (z : Fin c.i.B → C r)
    (f : Fin c.i.B → Bool) (rw : c.i.record=c.i.B+(c.h+r)) (bg : bits.length=c.i.g) (vn : c.i.B*c.h=c.i.n)
    (out : (evaluate c.A c.x bits v).1=SigmaAdaptiveOnline.flags f++full z++rest) (pos : 0<c.i.B)
    (plan : Plan R p) (prep : Machine) (keyWidth : ℕ)
    (compiled : c.i.solver=prep.andThenLin (SigmaQueueNativeRecord.backend p V keyWidth))
    (records : ∀ j k, SigmaAdaptiveStop.stop c.A c.x bits v j=some k → f j=true →
      let w := (entry c bits v z f j).2
      let u := plan.context w
      (SigmaReplayWitness.transcriptPrefix V (R:=R) u.y u.t).length=keyWidth ∧
      u.t.length=V.commit ∧ u.z.length=V.response ∧ Accepting p V.impl u.y u.t (List.ofFn (plan.old w)) u.z ∧
      ∀ x∈(uniformWord c.i.g).support,∀ y∈(uniformWord c.i.n).support,
        prep.run (encodeTuple [SigmaAdaptiveSplice.tapes c.i.g c.i.n (bits.take k) (SigmaAdaptiveStop.prior v j) x y,
          SigmaIndexedRows.row v z j])=PMF.pure (SigmaQueueNativeRecord.record p V u (List.ofFn (plan.old w))
            (List.ofFn (plan.fresh w x y)) (plan.answer w x y))) :
    ((SigmaIndexedReplay.machine c r).run (encodeTuple [bits,full v])).map SigmaQueueConditional.unpack=
      loop (SigmaAdaptiveQueue.slot c.i) (witness p V c plan) c.i.K (pending (SigmaIndexedConditional.initial c bits v z f)) := by
  apply Foundations.SigmaIndexedNativeWitness.joint <;> assumption

end Foundations.SigmaIndexedNativeWitness
