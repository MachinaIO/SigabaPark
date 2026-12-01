import Definitions.Def_Foundations_SAEPUnsignedDecoder

namespace Foundations.SAEPUnsignedDecoder
open SAEPEuclideanStep SAEPShortSolver SAEPNaturalDescent SAEPFrameStack


theorem _root_.solution (W w fuel : ℕ) (q : Phase) (st : List Frame) (hq : FitsPhase W q)
    (ht : ∀ f∈st,Fits W f) :
    let z := (step w)^[fuel] (q,st)
    FitsPhase W z.1 ∧ (∀ f∈z.2,Fits W f) ∧
      (tape W z.2).length≤(fuel+st.length)*(16*W+15) := by
  exact storage W w fuel q st hq ht

end Foundations.SAEPUnsignedDecoder
