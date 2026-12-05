import Definitions.Def_Foundations_SigmaQueueNativeSplice

namespace Foundations.SigmaIndexedNativeWitness
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed IDNamedFork SigmaReplayTapeLayout
open SigmaQueueShadow
open SigmaAdaptiveSchedule (Config)
open SigmaIndexedWitnessLaw (entry)
structure Plan (R : Relation) (p : Params) where
  context : Word → SigmaParsedWitness.Context R
  old : Word → C p.chalLen
  fresh : Word → Word → Word → C p.chalLen
  answer : Word → Word → Word → Word
noncomputable def witness {R : Relation} (p : Params) (V : Interface) (c : Config) (plan : Plan R p) (w : Word) :=
  let u := plan.context w
  (uniformWord c.i.g).bind fun x => (uniformWord c.i.n).bind fun y =>
    (SigmaParsedWitness.extractRun p V u (List.ofFn (plan.old w)) (List.ofFn (plan.fresh w x y)) (plan.answer w x y)).map
      (SigmaParsedWitness.valid (R:=R) u.y)
theorem joint {R : Relation} (p : Params) (V : Interface) (br : Branch R p V) (sound : SpecialSound R p V.impl)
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
  apply SigmaIndexedWitnessLaw.coupled c r bits rest v z f rw bg vn out pos
  intro j live
  cases h : SigmaAdaptiveStop.stop c.A c.x bits v j with
  | none => simp [entry,SigmaAdaptiveHandoff.rowOf,SigmaAdaptiveStop.row,h] at live
  | some k =>
    have fj : f j=true := by simpa [entry,SigmaAdaptiveHandoff.rowOf,SigmaAdaptiveStop.row,h] using live
    let w := (entry c bits v z f j).2
    let u := plan.context w
    obtain ⟨kw,ht,hz,ok,parse⟩ := records j k h fj
    have eq : w=SigmaAdaptiveQueue.packet c.i (bits.take k) (SigmaAdaptiveStop.prior v j) (SigmaIndexedRows.row v z j) := by
      simp [w,entry,SigmaAdaptiveHandoff.rowOf,SigmaAdaptiveStop.row,h,bg,vn,SigmaAdaptiveQueue.packet]
    change SigmaQueueConditional.hit c.i w=witness p V c plan w
    rw [eq] <;> conv_rhs => rw [←eq]
    apply SigmaQueueNativeSplice.trial p V br sound u (List.ofFn (plan.old w)) (by simp [IsChal]) ht hz ok c.i prep
    · rw [←bg];simp
    · unfold SigmaAdaptiveStop.prior
      exact (List.length_take_le ..).trans (vn ▸ Nat.mul_le_mul_right c.h j.isLt.le)
    · simp [SigmaIndexedRows.row,SigmaOriginalRows.row,selector,rw]
    · exact kw.symm ▸ compiled
    · exact parse
end Foundations.SigmaIndexedNativeWitness
