import Definitions.Def_Foundations_OAEPChallengeGames

namespace Foundations.OAEPChallengeGames
open Cslib Cslib.Probability SigabaNeo ROM OAEPGuardedGame OAEPPlusROM
open scoped ENNReal


theorem _root_.solution (p : RSA.Params) (keys : (RSA.primePairs p.primeBits p.e).Nonempty)
    (m t k : ℕ) (lower : ∀ pq∈(RSA.modLaw p keys).support,k≤(SAEPPlusRSA.widths (pq.1*pq.2) m t).seed)
    (A : Machine 3) (b : Bool) :
    CloseTo (SAEPPlusRSA.game p keys m t A b) (rsa p keys m t A b)
      (A.time*((3*A.time:ℕ)*(1/2^k:ℝ≥0∞))) := by
  exact rsa_hop p keys m t k lower A b

end Foundations.OAEPChallengeGames
