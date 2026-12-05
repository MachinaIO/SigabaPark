import Definitions.Def_Foundations_SigmaBookBitmapCost

namespace Foundations.SigmaBookBitmapCost
open SigabaNeo Cslib SigmaBookBitmap RSAHashWires RSAHashStages GQTape ShamirRoot MerkleBounds GQCost

theorem _root_.solution : ∃ K d : ℕ,∀ i : Arg,(bitmap i.A i.input i.g i.B i.h).cost≤K*(size i+1)^d := by
  apply uniform <;> assumption

end Foundations.SigmaBookBitmapCost
