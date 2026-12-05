import Definitions.Def_Foundations_BonehBoyenScheduleSetup

namespace Foundations.BonehBoyen.ScheduleSetup
open SigabaNeo Cslib PuncturedPoints ShamirRoot RSAHashStages RSAHashWires
open Cascade.PacketChain
open scoped ENNReal

theorem _root_.Foundations.BonehBoyen.native_programmed_signing_initialization (P : CP) (d : ℕ) (a b δ : F P) (us : List (F P)) (swap : Bool)
    (E : Evaluator P.val) (cap : us.length≤d) (good : -a∉us) :
    (stage P d b δ us swap E).M.run (SlotQueue.rawWord P d a)=PMF.pure (encodeTuple
      [SigningSetup.vk P true swap a δ (b*ExceptionalSchedule.value us a),
       encodeTuple (us.map (SlotWorker.row P a b us))]) := by sorry
end Foundations.BonehBoyen.ScheduleSetup
