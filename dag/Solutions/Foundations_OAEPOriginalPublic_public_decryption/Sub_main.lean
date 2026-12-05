import Definitions.Def_Foundations_OAEPOriginalPublic

namespace Foundations.OAEPOriginalPublic
open SigabaNeo Cslib Cslib.Probability ROM OAEPGuardedGame OAEPPlusROM
open OAEPChecksumTables OAEPChecksumClient OAEPCheckCommands OAEPPublicLedgerGame
open OAEPTDFPublicSearch SAEPPlusRSA SAEPOriginalCompletion
open scoped ENNReal


theorem _root_.solution (w : Widths) (D : Trapdoor) (hc : TDF.Correct D.t D.impl)
    (domain : ∀ k∈(TDF.keyGen D.t D.impl).support,TDF.samp D.t D.impl k.1=uniformWord (w.msg+w.tag+w.seed))
    (A : Machine 3) (b : Bool) :
    CloseTo ((OAEPPlusROM.game w D A b).map Prod.fst)
      ((TDF.keyGen D.t D.impl).bind fun k => publicGame false w (forward D k.1) A b
        (encodeTuple [TDF.paramsWord D.t,unary w.msg,unary w.seed,unary w.tag,k.1]))
      (A.time*((2:ℝ≥0∞)^w.tag)⁻¹) := by
  exact plus w D hc domain A b

end Foundations.OAEPOriginalPublic
