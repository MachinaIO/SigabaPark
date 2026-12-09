import Definitions.Def_Foundations_BonehBoyenScheduleSetup

namespace Foundations.BonehBoyen.ScheduleSetup
open SigabaNeo Cslib PuncturedPoints ShamirRoot RSAHashStages RSAHashWires
open Cascade.PacketChain
open scoped ENNReal

theorem _root_.solution (P : CP) (d : ℕ) (b δ : F P) (us : List (F P)) (swap : Bool)
    (E : Evaluator P.val) (cap : us.length≤d) :
    (Probability.PMF.uniformOfFintype (F P)).toOuterMeasure
      {a | (stage P d b δ us swap E).M.run (SlotQueue.rawWord P d a) ≠ PMF.pure (encodeTuple
        [SigningSetup.vk P true swap a δ (b*ExceptionalSchedule.value us a),
         encodeTuple (us.map (SlotWorker.row P a b us))])} ≤
      us.length*(P.val.q:ℝ≥0∞)⁻¹ :=
  Foundations.BonehBoyen.ScheduleSetup.exceptional P d b δ us swap E cap
end Foundations.BonehBoyen.ScheduleSetup
