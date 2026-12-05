import Definitions.Def_Foundations_AKEROMInputs

open Foundations
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
variable (e : ZMod q ≃ₗ[ZMod q] G)
open AKEROMInputs

theorem Foundations.AKE.ake6_oracle_input_agreement {K : Type} (H : Core G → K) (a blindP x b blindQ y : ZMod q) :
    H (left e (a+blindP) x (e (b+blindQ)) (e y))=
      H (right e (e (a+blindP)) (e x) (b+blindQ) y) := by
  sorry
