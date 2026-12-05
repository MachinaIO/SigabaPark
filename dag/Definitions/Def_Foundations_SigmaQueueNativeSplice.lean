import Definitions.Def_Foundations_SigmaQueueNativeRecord
import Definitions.Def_Foundations_SigmaIndexedWitnessLaw
namespace Foundations.SigmaQueueNativeSplice
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed SigmaParsedWitness
open IDNamedFork SigmaReplayTapeLayout
theorem trial {R : Relation} (p : Params) (V : Interface) (br : Branch R p V) (sound : SpecialSound R p V.impl)
    (u : Context R) (old : List Bool) (ho : IsChal p old) (ht : u.t.length=V.commit) (hz : u.z.length=V.response)
    (ok : Accepting p V.impl u.y u.t old u.z) (i : SigmaAdaptiveQueue.Config) (prep : Machine)
    (b d rec : List Bool) (bg : b.length ≤ i.g) (dn : d.length ≤ i.n) (sz : rec.length=i.record)
    (fresh : List Bool → List Bool → C p.chalLen) (answer : List Bool → List Bool → List Bool)
    (compiled : i.solver=prep.andThenLin (SigmaQueueNativeRecord.backend p V
      (SigmaReplayWitness.transcriptPrefix V (R:=R) u.y u.t).length))
    (parse : ∀ x ∈ (uniformWord i.g).support, ∀ y ∈ (uniformWord i.n).support,
      prep.run (encodeTuple [SigmaAdaptiveSplice.tapes i.g i.n b d x y,rec])=
        PMF.pure (SigmaQueueNativeRecord.record p V u old (List.ofFn (fresh x y)) (answer x y))) :
    SigmaQueueConditional.hit i (SigmaAdaptiveQueue.packet i b d rec)=
      (uniformWord i.g).bind fun x => (uniformWord i.n).bind fun y =>
        (extractRun p V u old (List.ofFn (fresh x y)) (answer x y)).map (valid (R:=R) u.y) := by
  rw [SigmaQueueConditional.splice i b d rec bg dn sz]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  rw [SigmaQueueConditional.raw,compiled,Machine.run_andThenLin,parse _ hx _ hy,PMF.pure_bind]
  simp only [SigmaQueueWitness.head]
  exact SigmaQueueNativeRecord.native p V br sound u old _ _ ht ho (by simp [IsChal]) hz ok
end Foundations.SigmaQueueNativeSplice
