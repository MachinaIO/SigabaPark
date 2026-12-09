import Definitions.Def_Foundations_SigmaAdaptiveBatchCost

namespace Foundations.SigmaAdaptiveBatchCost
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot Yao.PrepWriter Cascade.PacketRoute MerkleBounds
open SigmaAdaptiveBatch SigmaAdaptiveQueue

theorem _root_.solution : ∃ C d : ℕ,∀ a : Args,(machine a.i a.N a.h).cost≤C*(size a+1)^d := by
  apply uniform <;> assumption

end Foundations.SigmaAdaptiveBatchCost
