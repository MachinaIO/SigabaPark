import Definitions.Def_Foundations_OAEPSlotExtraction

namespace Foundations.OAEPSlotExtraction
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM ROMKDF GGMHM GlueP


theorem _root_.solution : ∃ K d : ℕ,∀ (p : ROM.Params) (A : Machine 1) (j k : ℕ),j≤A.time →
    (machine p A j k).cost≤K*(1+p.maxInput+p.outLen+A.cost+k)^d := by
  exact uniform

end Foundations.OAEPSlotExtraction
