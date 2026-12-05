import Definitions.Def_Foundations_PasswordID
import Definitions.Def_Foundations_NumberKit

open Foundations SigabaNeo

theorem Foundations.PasswordID.direct_from_oneWay
    (n bits : ℕ) (hash : Machine) (digest : List Bool → List Bool)
    (hh : ∀ w : List Bool, w.length = n → hash.run w = PMF.pure (digest w))
    (hard : (PasswordID.inversion n digest).HardAt bits) (A : Machine) :
    (PasswordID.direct n hash A true).toReal = (PasswordID.inversion n digest).gain A ∧
    WinBits bits A.cost (PasswordID.direct n hash A true).toReal := by
  sorry
