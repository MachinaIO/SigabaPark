import Definitions.Def_Foundations_OAEPExposedClient
namespace Foundations.OAEPExposedClient
open SigabaNeo Cslib Cslib.Probability ROM OAEPJournalInterpreter OAEPPlusROM
open OAEPGuardedGame OAEPTDFPublicSearch SAEPPlusRSA SAEPOriginalCompletion
open scoped ENNReal
theorem plus_three_port_relay (w : Widths) (D : Trapdoor) (hc : TDF.Correct D.t D.impl)
    (domain : ∀ k∈(TDF.keyGen D.t D.impl).support,TDF.samp D.t D.impl k.1=uniformWord (w.msg+w.tag+w.seed))
    (A : Machine 3) (b : Bool) :
    CloseTo ((OAEPPlusROM.game w D A b).map Prod.fst)
      ((TDF.keyGen D.t D.impl).bind fun k => (execute false w (forward D k.1) A b
        (encodeTuple [TDF.paramsWord D.t,unary w.msg,unary w.seed,unary w.tag,k.1])).map (fun z => z.1.1))
      (A.time*((2:ℝ≥0∞)^w.tag)⁻¹) := by
  sorry
end Foundations.OAEPExposedClient
