import Definitions.Def_Foundations_SAEPTerminalLocality

namespace Foundations.SAEPTerminalLocality
open SigabaNeo Cslib Turing RSA SAEPDriverTransfer SAEPInstancePredictor SAEPBlindedPredictions

theorem _root_.solution (E : Machine) : ¬Decodes ⟨3,5⟩ 1 E := by
  exact SAEPTerminalLocality.unbounded_impossible E
end Foundations.SAEPTerminalLocality
