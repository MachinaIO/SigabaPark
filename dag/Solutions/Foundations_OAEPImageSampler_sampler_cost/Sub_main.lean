import Definitions.Def_Foundations_OAEPImageSampler

namespace Foundations.OAEPImageSampler
open SigabaNeo SigabaNeo.Tape Cslib ROM OAEPGuardedGame


theorem _root_.solution : ∃ K d : ℕ,∀ D : Trapdoor,(machine D).cost≤K*(1+D.t.secBits+TDF.cost D.impl)^d := by
  exact uniform

end Foundations.OAEPImageSampler
