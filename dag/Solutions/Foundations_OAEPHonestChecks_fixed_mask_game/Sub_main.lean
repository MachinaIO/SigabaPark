import Definitions.Def_Foundations_OAEPHonestChecks

namespace Foundations.OAEPHonestChecks
open SigabaNeo Cslib Cslib.Probability ROM OAEPPlusROM OAEPCheckCommands OAEPChecksumClient
open OAEPChecksumDecryptionLaw
open scoped ENNReal


theorem _root_.solution (sa : Bool) (w : Widths) (G H F I raw : Word → Word) (bit : Bool)
    (A : Machine 3) (arg : Word) :
    let st : List Word × K w := ([],fun _ => none)
    CloseTo ((A.runWith (handler (choose sa w G H F I raw bit) (FOFalsePositive.lazy (coins w)
        (commit w) (fun c : Claim w => c.map Prod.fst) none)) arg st).map Prod.fst)
      ((complete (coins w) st).bind fun t => (A.runWith (honest sa w G H F I raw bit) arg t).map Prod.fst)
      (A.time*((2:ℝ≥0∞)^w.tag)⁻¹) := by
  exact honest_to_exposed sa w G H F I raw bit A arg

end Foundations.OAEPHonestChecks
