import Definitions.Def_Foundations_OAEPLazyPublic

namespace Foundations.OAEPLazyPublic
open SigabaNeo Cslib Cslib.Probability ROM OAEPPlusROM OAEPJournalInterpreter OAEPSharedPorts OAEPSharedScripts
open OAEPChecksumTables OAEPPublicLedgerGame OAEPTranscriptSearch
open scoped ENNReal
open OAEPGuardedGame OAEPTDFPublicSearch SAEPPlusRSA SAEPOriginalCompletion


theorem _root_.solution (rp : RSA.Params) (keys : (RSA.primePairs rp.primeBits rp.e).Nonempty)
    (m t L : ℕ) (positive : 0<L)
    (margin : ∀ pq∈RSA.primePairs rp.primeBits rp.e,(2*L+1)*(m+t)≤L*(pq.1*pq.2).size)
    (A : Machine 3) (b : Bool) :
    CloseTo ((SAEPPlusRSA.game rp keys m t A b).map Prod.fst)
      ((RSA.modLaw rp keys).bind fun pq =>
        let N := pq.1*pq.2
        OAEPLazyPublic.game true (widths N m t) (image N rp.e) A b
          (encodeTuple (RSA.paramsWords rp++[digits N.size N,unary m,unary t])))
      (A.time*((2:ℝ≥0∞)^t)⁻¹) := by
  exact rsa rp keys m t L positive margin A b

end Foundations.OAEPLazyPublic
