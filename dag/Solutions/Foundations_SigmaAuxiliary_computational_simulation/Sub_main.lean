import Definitions.Def_Foundations_SigmaAuxiliary

open Foundations.SigmaAuxiliary Foundations.SigmaCompose
variable {C X Y A V T Z : Type} (P : Protocol C V (Y × A) T Z) (R : X → Y → Prop) (prep : X → Y → PMF (A × V)) (dummy : Y → PMF A) (project : V → X)

/-- Section 20.4.3. In the augmented protocol, every distinguisher on either the honest or simulated transcript induces the same explicit test applied to the real or dummy auxiliary commitment. -/
theorem solution (hv : P.HVZK) (valid : ∀ x y,R x y → ∀ a∈(prep x y).support,P.rel a.2 (y,a.1))
    (x y) (hxy : R x y) (c : C) (D : ((A × T) × Z) → PMF Bool) :
    let O := outer P R prep dummy project
    (O.view x y c).bind D = ((prep x y).map Prod.fst).bind (auxTest P y c D) ∧
    (O.sim y c).bind D = (dummy y).bind (auxTest P y c D) := by
  exact distinguishing_law P R prep dummy project hv valid x y hxy c D
