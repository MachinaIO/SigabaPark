import Definitions.Def_Foundations_AKEROMInputs

open Foundations
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
variable (e : ZMod q ≃ₗ[ZMod q] G)
open AKEROMInputs

theorem Foundations.AKE.ake6_cross_term (a s x b t y : ZMod q) :
    crossTerm (a+s) (e ((a+s+x)*(b+t+y))) (e (x*y)) (e (b+t)) (e y)-t • e x=e (x*b) := by
  sorry
