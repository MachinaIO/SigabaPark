import Definitions.Def_Foundations_SigmaTernaryView

namespace Foundations.SigmaTernaryView
open Cslib SigabaNeo Crypto.Protocols.SigmaProtocol

theorem _root_.solution (M : Machine) (x : List Bool) (read : List Bool → (F × F) × F) :
    (M.run x).map read ≠ transcript := by
  exact impossible M x read

end Foundations.SigmaTernaryView
