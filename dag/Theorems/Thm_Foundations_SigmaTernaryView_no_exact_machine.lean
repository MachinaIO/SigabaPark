import Definitions.Def_Foundations_SigmaTernaryView

namespace Foundations.SigmaTernaryView
open Cslib SigabaNeo Crypto.Protocols.SigmaProtocol

theorem no_exact_machine (M : Machine) (x : List Bool) (read : List Bool → (F × F) × F) :
    (M.run x).map read ≠ transcript := by
  sorry

end Foundations.SigmaTernaryView
