import Definitions.Def_Foundations_BonehBoyenPowerAccumulator

namespace Foundations.BonehBoyen.PowerAccumulator
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ShamirRoot RSAHashWires RSAHashStages PuncturedPoints

theorem _root_.solution (P : CP) (n : ℕ) (u : F P) (xs : List (Row P)) (len : xs.length=n+1) :
    (machine P n).M.run (encodeTuple [encodeTuple (regs P u xs)])=PMF.pure (P.val.g1 (u+total P xs).val) :=
  Foundations.BonehBoyen.PowerAccumulator.run P n u xs len
end Foundations.BonehBoyen.PowerAccumulator
