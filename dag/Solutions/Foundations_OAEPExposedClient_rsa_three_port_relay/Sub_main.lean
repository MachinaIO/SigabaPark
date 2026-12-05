import Definitions.Def_Foundations_OAEPExposedClient
namespace Foundations.OAEPExposedClient
open SigabaNeo Cslib Cslib.Probability ROM OAEPJournalInterpreter OAEPPlusROM
open OAEPGuardedGame OAEPTDFPublicSearch SAEPPlusRSA SAEPOriginalCompletion
open scoped ENNReal
theorem _root_.solution (rp : RSA.Params) (keys : (RSA.primePairs rp.primeBits rp.e).Nonempty)
    (m t L : ℕ) (positive : 0<L)
    (margin : ∀ pq∈RSA.primePairs rp.primeBits rp.e,(2*L+1)*(m+t)≤L*(pq.1*pq.2).size)
    (A : Machine 3) (b : Bool) :
    CloseTo ((SAEPPlusRSA.game rp keys m t A b).map Prod.fst)
      ((RSA.modLaw rp keys).bind fun pq =>
        let N := pq.1*pq.2
        (execute true (widths N m t) (image N rp.e) A b
          (encodeTuple (RSA.paramsWords rp++[digits N.size N,unary m,unary t]))).map (fun z => z.1.1))
      (A.time*((2:ℝ≥0∞)^t)⁻¹) := by
  exact OAEPExposedClient.rsa rp keys m t L positive margin A b
end Foundations.OAEPExposedClient
