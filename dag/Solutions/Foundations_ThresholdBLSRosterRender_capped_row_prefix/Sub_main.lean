import Definitions.Def_Foundations_ThresholdBLSRosterRender

namespace Foundations.ThresholdBLSRosterRender
open SigabaNeo SigabaNeo.Tape.Prog Cslib ThresholdBLSSelection ThresholdBLSGroupReply
open ThresholdBLSRuntimeGroups ThresholdBLSLinear
variable {n R : ℕ} (counts : Fin n → ℕ)

theorem _root_.solution (N w : ℕ) (hn : n≤N) (hr : (order counts).length≤R)
    (ys : Fin R → W) (v : Row counts → W) (hw : ∀ j,(ys j).length=w)
    (live : ∀ j : Fin (order counts).length,ys (Fin.castLE hr j)=v (row counts j)) :
    (ThresholdBLSRuntimeGroups.machine (2*w+1) N R).run (encodeTuple [
      schedule (List.ofFn counts),encodeTuple (List.ofFn ys)])=PMF.pure (ThresholdBLSSelection.grouped counts v) := by
  apply Foundations.ThresholdBLSRosterRender.render <;> assumption
end Foundations.ThresholdBLSRosterRender
