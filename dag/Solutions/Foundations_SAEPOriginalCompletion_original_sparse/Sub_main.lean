import Definitions.Def_Foundations_SAEPOriginalCompletion

namespace Foundations.SAEPOriginalCompletion
open SigabaNeo Cslib Cslib.Probability ROM OAEPGuardedGame OAEPPlusROM SAEPPlusRSA
open scoped ENNReal


theorem _root_.solution (rp : RSA.Params) (keys : (RSA.primePairs rp.primeBits rp.e).Nonempty)
    (m t : ℕ) (A : Machine 3) (b : Bool) :
    CloseTo ((SAEPPlusRSA.game rp keys m t A b).map Prod.fst)
      ((RSA.modLaw rp keys).bind fun pq =>
        let N := pq.1*pq.2
        let w := widths N m t
        OAEPOriginalCompletion.sparse true w (image N rp.e) (root w N (exponent rp.e ((pq.1-1)*(pq.2-1))))
          A b (encodeTuple (RSA.paramsWords rp++[digits N.size N,unary m,unary t])))
      (A.time*((2:ℝ≥0∞)^t)⁻¹) := by
  exact sparse rp keys m t A b

end Foundations.SAEPOriginalCompletion
