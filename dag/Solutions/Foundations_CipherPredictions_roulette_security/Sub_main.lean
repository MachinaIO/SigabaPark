import Definitions.Def_Foundations_CipherGuessBounds

open Foundations SigabaNeo CipherFixedQuery

theorem solution (p : Cipher.Params) (im : Impl Cipher.sig) (hs : Cipher.SemanticallySecure p im)
    (enc : Fin 37 → List Bool) (L : ℕ) (hL : L ∈ p.msgLens)
    (hl : ∀ r, (enc r).length = L) (A : Machine) :
    rouletteSuccess p im enc A - 18/37 ≤ 4*wordError p im L 2 A := by
  exact roulette p im hs enc L hL hl A
