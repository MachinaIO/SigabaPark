import Definitions.Def_Foundations_AKEROMDHBound

open Foundations
open SigabaNeo Cslib Cslib.Probability.PMF AKEPartner AKEROMInputs AKEPublicROQuery AKEROMTargetHost
open AKEROMCompletionLoss
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
open AKEROMDHBound

theorem solution (e : ZMod q ≃ₗ[ZMod q] G) (enc : G → W) (read : W → Option G)
    (codec : ∀ z,read (enc z)=some z) (a x b y : ZMod q) (idP idQ : W)
    (p : ROM.Params) (make : W → W) (A : Machine 2) (input : W) (s : History) (n : ℕ)
    (clean : s.publicLog=[]) :
    let raw := wire enc (left e a x (e b) (e y)) [idP,idQ]
    (runs p raw make A input s n).toOuterMeasure {r | r.1∈r.2.guesses}≤
      score p raw make A input s n (solve read a (e b) (e y) 0) (e (x*b)) := by
  exact AKEROMDHBound.ake5 e enc read codec a x b y idP idQ p make A input s n clean
