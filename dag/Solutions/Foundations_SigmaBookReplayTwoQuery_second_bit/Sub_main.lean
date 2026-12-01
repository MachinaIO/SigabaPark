import Definitions.Def_Foundations_SigmaBookReplayTwoQuery

namespace Foundations.SigmaBookReplayTwoQuery
open SigabaNeo Cslib

theorem _root_.solution : (frozen true).toReal=1 ∧ (book true).toReal=1/2 := by
  apply distinguishes <;> assumption

end Foundations.SigmaBookReplayTwoQuery
