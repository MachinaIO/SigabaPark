import Definitions.Def_Foundations_AKEPublicROQuery

open Foundations
open SigabaNeo Cslib Cslib.Probability.PMF AKEPartner AKEROMInputs
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
open AKEPublicROQuery

theorem solution (e : ZMod q ≃ₗ[ZMod q] G) (enc : G → W) (read : W → Option G)
    (codec : ∀ u, read (enc u)=some u) (a x b y : ZMod q) (p t : W) :
    solve read a (e b) (e y) 0 (wire enc (left e a x (e b) (e y)) [p,t])=some (e (x*b)) := by
  exact AKEPublicROQuery.unblinded e enc read codec a x b y p t
