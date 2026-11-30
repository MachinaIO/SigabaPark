import Definitions.Def_Foundations_HybridROMCPA

namespace Foundations.HybridROMCPA
open SigabaNeo Cslib ROM HybridROMChallenge
variable (h : ROM.Params) (p : PKE.Params)

theorem _root_.solution (μ : PMF Instance) (valid : ∀ a ∈ μ.support,a.secret.length ≤ h.maxInput)
    (E : DEM) (A : Machine 2) :
    advantage h p μ E A true ≤ advantage h p μ E A false + 2*max (hit h p μ E true A) (hit h p μ E false A) := by
  exact challenge_gap h p μ valid E A

end Foundations.HybridROMCPA
