import Definitions.Def_Foundations_AKEROMResponder

open Foundations
open SigabaNeo Cslib Cslib.Probability.PMF AKEPartner AKEROMInputs AKEPublicROQuery AKEROMTargetHost
open AKEROMCompletionLoss AKEROMDHBound
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
open AKEROMResponder

theorem Foundations.AKE.rom_ephemeral_dh_bound (e : ZMod q ≃ₗ[ZMod q] G) (enc : G → W) (read : W → Option G)
    (codec : ∀ z,read (enc z)=some z) (a x b y : ZMod q) (ids : List W)
    (p : ROM.Params) (make : W → W) (A : Machine 2) (input : W) (s : History) (n : ℕ)
    (clean : s.publicLog=[]) :
    let raw := wire enc (left e a x (e b) (e y)) ids
    (runs p raw make A input s n).toOuterMeasure {r | r.1∈r.2.guesses}≤
      score p raw make A input s n (ephemeral read) (e (x*y)) := by
  exact AKEROMResponder.ephemeral_bound e enc read codec a x b y ids p make A input s n clean
