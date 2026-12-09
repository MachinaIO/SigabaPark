import Definitions.Def_Foundations_OAEPChecksumGames

namespace Foundations.OAEPChecksumGames
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPGuardedGame OAEPPlusROM
open scoped ENNReal


theorem _root_.solution (p : RSA.Params) (keys : (RSA.primePairs p.primeBits p.e).Nonempty)
    (m t : ℕ) (A : Machine 3) (b : Bool) :
    CloseTo (SAEPPlusRSA.game p keys m t A b) (rsaGame p keys m t A b)
      (A.time*((2:ℝ≥0∞)^t)⁻¹) := by
  exact rsa_hop p keys m t A b

end Foundations.OAEPChecksumGames
