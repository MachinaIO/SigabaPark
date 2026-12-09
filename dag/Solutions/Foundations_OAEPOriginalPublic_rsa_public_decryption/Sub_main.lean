import Definitions.Def_Foundations_OAEPOriginalPublic

namespace Foundations.OAEPOriginalPublic
open SigabaNeo Cslib Cslib.Probability ROM OAEPGuardedGame OAEPPlusROM
open OAEPChecksumTables OAEPChecksumClient OAEPCheckCommands OAEPPublicLedgerGame
open OAEPTDFPublicSearch SAEPPlusRSA SAEPOriginalCompletion
open scoped ENNReal


theorem _root_.solution (rp : RSA.Params) (keys : (RSA.primePairs rp.primeBits rp.e).Nonempty)
    (m t : ℕ) (fits : ∀ pq∈RSA.primePairs rp.primeBits rp.e,2^(width (widths (pq.1*pq.2) m t))≤pq.1*pq.2)
    (A : Machine 3) (b : Bool) :
    CloseTo ((SAEPPlusRSA.game rp keys m t A b).map Prod.fst)
      ((RSA.modLaw rp keys).bind fun pq =>
        let N := pq.1*pq.2
        publicGame true (widths N m t) (image N rp.e) A b
          (encodeTuple (RSA.paramsWords rp++[digits N.size N,unary m,unary t])))
      (A.time*((2:ℝ≥0∞)^t)⁻¹) := by
  exact rsa rp keys m t fits A b

end Foundations.OAEPOriginalPublic
