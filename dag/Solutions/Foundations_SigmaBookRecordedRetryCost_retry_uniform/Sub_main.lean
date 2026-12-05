import Definitions.Def_Foundations_SigmaBookRecordedRetryCost

namespace Foundations.SigmaBookRecordedRetryCost
open SigabaNeo Cslib SigmaBookReplay SigmaBookBitmap SigmaBookRecordTapes

theorem _root_.solution : ∃ K d : ℕ, ∀ (A : Machine 1) (x : List Bool) (i : Lengths) (B h : ℕ),
    (recorder A x i B h).cost≤K*(A.cost+x.length+SigmaBookReplay.size i+B+h+1)^d := by
  apply uniform <;> assumption

end Foundations.SigmaBookRecordedRetryCost
