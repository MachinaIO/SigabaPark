import Definitions.Def_Foundations_AuthenticatedRejection

open SigabaNeo Foundations Foundations.AuthenticatedRejection

theorem solution (p : Cipher.Params) (impl : Impl AE.sig) (one : Bool)
    (A : Machine 2) :
    let rej := fun b => game p impl one b true A
    |outputsOne (AE.ccaExp p impl one false A) - outputsOne (AE.ccaExp p impl one true A)| ≤
      |outputsOne (rej false) - outputsOne (rej true)| +
      prob (rej false) (fun y => y.2.2 = true) + prob (rej true) (fun y => y.2.2 = true) := by
  dsimp only
  have h₀ := abs_le.mp (hop p impl one false A)
  have h₁ := abs_le.mp (hop p impl one true A)
  have hh := abs_le.mp (le_refl |outputsOne (game p impl one false true A) -
    outputsOne (game p impl one true true A)|)
  rw [abs_le]
  constructor <;> linarith
