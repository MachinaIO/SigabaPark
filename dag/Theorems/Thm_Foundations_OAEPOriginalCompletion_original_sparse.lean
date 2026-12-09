import Definitions.Def_Foundations_OAEPOriginalCompletion

namespace Foundations.OAEPOriginalCompletion
open SigabaNeo Cslib Cslib.Probability ROM OAEPGuardedGame OAEPPlusROM OAEPJournalInterpreter
open OAEPSharedPorts OAEPChecksumTables OAEPTDFPublicSearch
open scoped ENNReal


theorem original_sparse (w : Widths) (D : Trapdoor) (A : Machine 3) (b : Bool) :
    CloseTo ((OAEPPlusROM.game w D A b).map Prod.fst)
      ((TDF.keyGen D.t D.impl).bind fun k => sparse false w (forward D k.1) (inverse D k.2) A b
        (encodeTuple [TDF.paramsWord D.t,unary w.msg,unary w.seed,unary w.tag,k.1]))
      (A.time*((2:ℝ≥0∞)^w.tag)⁻¹) := by
  sorry

end Foundations.OAEPOriginalCompletion
