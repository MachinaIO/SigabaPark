import Definitions.Def_Foundations_AKEROMInputs

open Foundations
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
variable (e : ZMod q ≃ₗ[ZMod q] G)
open AKEROMInputs

theorem solution (a x b y : ZMod q) :
    crossTerm a (e ((a+x)*(b+y))) (e (x*y)) (e b) (e y)=e (x*b) := by
  exact AKEROMInputs.cdh_identity e a x b y
