import Definitions.Def_Foundations_AKEROMInputs

open Foundations
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
variable (e : ZMod q ≃ₗ[ZMod q] G)
open AKEROMInputs

theorem solution {K : Type} (H : Core G × List Bool × List Bool → K) (p t : List Bool)
    (a x b y : ZMod q) :
    H (left e a x (e b) (e y),p,t)=H (right e (e a) (e x) b y,p,t) := by
  exact AKEROMInputs.ake5 e H p t a x b y
