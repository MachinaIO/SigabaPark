import Definitions.Def_Foundations_OAEPChecksumTables

namespace Foundations.OAEPChecksumTables
open SigabaNeo Cslib Cslib.Probability ROM OAEPPlusROM OAEPCheckCommands OAEPChecksumClient OAEPHonestChecks
open scoped ENNReal


theorem _root_.solution (sa : Bool) (w : Widths) (F I : Word → Word) (bit : Bool)
    (A : Machine 3) (arg : Word) :
    let st : List Word × OAEPChecksumDecryptionLaw.K w := ([],fun _ => none)
    CloseTo ((tables w).bind fun a => (A.runWith (handler
      (choose sa w (g sa w a) (h w a) F I (rawAt w a) bit)
      (FOFalsePositive.lazy (coins w) (commit w) (fun c : Claim w => c.map Prod.fst) none)) arg st).map Prod.fst)
      ((tables w).bind fun t => (A.runWith (single sa w F I bit) arg ([],t)).map Prod.fst)
      (A.time*((2:ℝ≥0∞)^w.tag)⁻¹) := by
  exact coupled sa w F I bit A arg

end Foundations.OAEPChecksumTables
