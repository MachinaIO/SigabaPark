import Definitions.Def_Foundations_SAEPTerminalUnblind
namespace Foundations.SAEPTerminalUnblind
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot MerkleBounds
theorem _root_.solution : ∃ C e : ℕ,∀ w d : ℕ,(finish w d).M.cost≤C*(w+d+1)^e := by
  exact SAEPTerminalUnblind.uniform 
end Foundations.SAEPTerminalUnblind
