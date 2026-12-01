import Definitions.Def_Foundations_BonehBoyenPowerAccumulator

namespace Foundations.BonehBoyen.PowerAccumulator
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ShamirRoot RSAHashWires RSAHashStages PuncturedPoints

theorem _root_.Foundations.BonehBoyen.runtime_power_dot_product (P : CP) (n : ℕ) (u : F P) (xs : List (Row P)) (len : xs.length=n+1) :
    (machine P n).M.run (encodeTuple [encodeTuple (regs P u xs)])=PMF.pure (P.val.g1 (u+total P xs).val) := by sorry
end Foundations.BonehBoyen.PowerAccumulator
