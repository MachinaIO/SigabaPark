import Definitions.Def_Foundations_AKEROMResponder

open Foundations
open SigabaNeo Cslib Cslib.Probability.PMF AKEPartner AKEROMInputs AKEPublicROQuery AKEROMTargetHost
open AKEROMCompletionLoss AKEROMDHBound
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
open AKEROMResponder

theorem Foundations.AKE.rom_responder_authentication_dh_bound (e : ZMod q ≃ₗ[ZMod q] G) (enc : G → W) (read : W → Option G)
    (codec : ∀ z,read (enc z)=some z) (a u x b t y : ZMod q) (ids : List W)
    (p : ROM.Params) (make : W → W) (A : Machine 2) (input : W) (s : History) (n : ℕ)
    (clean : s.publicLog=[]) :
    let raw := wire enc (left e (a+u) x (e (b+t)) (e y)) ids
    (runs p raw make A input s n).toOuterMeasure {r | r.1∈r.2.guesses}≤
      score p raw make A input s n (solve read (b+t) (e (a+u)) (e x) (u • e y)) (e (a*y)) := by
  exact AKEROMResponder.authentication_bound e enc read codec a u x b t y ids p make A input s n clean
