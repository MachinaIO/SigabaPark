import Definitions.Def_Foundations_SigmaAdaptiveRowCost

namespace Foundations.SigmaAdaptiveRowCost
open SigabaNeo Cslib MerkleBounds ShamirRoot SigmaAdaptiveRowWriter Yao.PrepWriter Cascade.PacketRoute

theorem _root_.solution : ∃ K d : ℕ,∀ N g n ell,(stage N g n ell).M.cost≤K*(N+g+n+ell+1)^d := by
  apply uniform <;> assumption

end Foundations.SigmaAdaptiveRowCost
