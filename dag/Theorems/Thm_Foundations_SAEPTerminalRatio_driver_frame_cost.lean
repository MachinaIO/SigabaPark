import Definitions.Def_Foundations_SAEPTerminalRatio
namespace Foundations.SAEPTerminalRatio
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing ROM
open GGMHM GlueP RSAHashStages RSAHashWires MerkleBounds SAEPBlindedPredictions
theorem driver_frame_cost : ∃ K d : ℕ,∀ w E t : ℕ,(machine w E t).cost≤K*(w+E+t+1)^d := by
  sorry
end Foundations.SAEPTerminalRatio
