import Definitions.Def_Foundations_SAEPTerminalNumerator
namespace Foundations.SAEPTerminalNumerator
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing RSAHashStages RSAHashWires ShamirRoot MerkleBounds
theorem _root_.solution : ∃ C e : ℕ,∀ w k t : ℕ,(algorithm w k t).M.cost≤C*(w+k+t+1)^e := by
  exact SAEPTerminalNumerator.uniform 
end Foundations.SAEPTerminalNumerator
