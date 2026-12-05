import Definitions.Def_Foundations_AKEPublicROQuery

open Foundations
open SigabaNeo Cslib Cslib.Probability.PMF AKEPartner AKEROMInputs
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
open AKEPublicROQuery

theorem Foundations.AKE.ake6_public_query_extraction (e : ZMod q ≃ₗ[ZMod q] G) (enc : G → W) (read : W → Option G)
    (codec : ∀ u, read (enc u)=some u) (a s x b t y : ZMod q) :
    solve read (a+s) (e (b+t)) (e y) (t • e x)
      (wire enc (left e (a+s) x (e (b+t)) (e y)) [])=some (e (x*b)) := by
  sorry
