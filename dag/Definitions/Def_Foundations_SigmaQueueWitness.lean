import Definitions.Def_Foundations_SigmaIndexedConditional
import Definitions.Def_Foundations_SigmaParsedWitnessMachine

namespace Foundations.SigmaQueueWitness
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed SigmaParsedWitness
open SigmaReplayTapeLayout IDNamedFork
theorem head (n : ℕ) (w : List Bool) :
    (SigmaReplayFixedWidth.norm (n+1) w).headD false=w.headD false := by
  cases w <;> simp [SigmaReplayFixedWidth.norm,SigmaReplayFixedWidth.wiresAt,List.range_succ_eq_map,
    RSAHashWires.read]
theorem tag {R : Relation} (p : Params) (V : Interface) (u : Context R) (old e ans : List Bool) :
    (extractRun p V u old e ans).map (fun x => x.headD false)=PMF.pure (decide (old≠e) && eligible p V u e ans) := by
  unfold extractRun
  split
  next hit =>
    simp [PMF.map_comp,Function.comp_def,PMF.map_const,Function.const_def,hit.1,hit.2]
  next miss =>
    have b : (decide (old≠e) && eligible p V u e ans)=false := by simpa [Bool.and_eq_true] using miss
    rw [b,PMF.pure_map];rfl
theorem comparison {R : Relation} (p : Params) (V : Interface) (br : Branch R p V)
    (sound : SpecialSound R p V.impl) (u : Context R) (old : List Bool)
    (ho : IsChal p old) (ht : u.t.length=V.commit) (hz : u.z.length=V.response)
    (ok : Accepting p V.impl u.y u.t old u.z) (i : SigmaAdaptiveQueue.Config)
    (b d rec : List Bool) (bg : b.length≤ i.g) (dn : d.length≤ i.n) (sz : rec.length=i.record)
    (fresh : List Bool → List Bool → C p.chalLen) (answer : List Bool → List Bool → List Bool)
    (runs : ∀ x ∈ (uniformWord i.g).support, ∀ y ∈ (uniformWord i.n).support,
      i.solver.run (encodeTuple [SigmaAdaptiveSplice.tapes i.g i.n b d x y,rec]) =
        extractRun p V u old (List.ofFn (fresh x y)) (answer x y)) :
    SigmaQueueConditional.hit i (SigmaAdaptiveQueue.packet i b d rec)=
      (uniformWord i.g).bind fun x => (uniformWord i.n).bind fun y =>
        (extractRun p V u old (List.ofFn (fresh x y)) (answer x y)).map (valid (R:=R) u.y) := by
  rw [SigmaQueueConditional.splice i b d rec bg dn sz]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  rw [SigmaQueueConditional.raw,runs x hx y hy]
  simp only [head]
  exact (tag ..).trans (one p V br sound u old (List.ofFn (fresh x y)) (answer x y) ht ho (by simp [IsChal]) hz ok).symm
end Foundations.SigmaQueueWitness
