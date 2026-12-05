import Definitions.Def_Foundations_AKEROMCompletionLoss

/-! # The AKE5 and AKE6 group outputs in the adaptive confirmation inequality
The postprocessor sees one indexed public hash query. For AKE5 it subtracts
the known mixed and ephemeral contributions. For the blinded AKE6 input it
also subtracts the blinding correction. Both inequalities charge an actual
clocked observer and keep the independent confirmation-guessing term.
-/
namespace Foundations.AKEROMDHBound
open SigabaNeo Cslib Cslib.Probability.PMF AKEPartner AKEROMInputs AKEPublicROQuery AKEROMTargetHost
open AKEROMCompletionLoss
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

noncomputable def score (p : ROM.Params) (word : W) (make : W → W) (A : Machine 2) (input : W)
    (s : History) (n : ℕ) (recover : W → Option G) (target : G) :=
  ((A.time+1 : ℕ):ENNReal)*(((uniformOfFintype (Fin (A.time+1))).bind fun j =>
    (runs p word make A input s n).map (event (fun r =>
      (r.2.base.publicLog[j.val]?).bind recover=some target))) true) +
    (A.time:ENNReal)*((1:ENNReal)/2^n)

theorem ake5 (e : ZMod q ≃ₗ[ZMod q] G) (enc : G → W) (read : W → Option G)
    (codec : ∀ z,read (enc z)=some z) (a x b y : ZMod q) (idP idQ : W)
    (p : ROM.Params) (make : W → W) (A : Machine 2) (input : W) (s : History) (n : ℕ)
    (clean : s.publicLog=[]) :
    let raw := wire enc (left e a x (e b) (e y)) [idP,idQ]
    (runs p raw make A input s n).toOuterMeasure {r | r.1∈r.2.guesses}≤
      score p raw make A input s n (solve read a (e b) (e y) 0) (e (x*b)) := by
  intro raw
  exact bound _ _ _ _ _ _ _ clean _ _ (unblinded e enc read codec a x b y idP idQ)

theorem ake6 (e : ZMod q ≃ₗ[ZMod q] G) (enc : G → W) (read : W → Option G)
    (codec : ∀ z,read (enc z)=some z) (a u x b t y : ZMod q)
    (p : ROM.Params) (make : W → W) (A : Machine 2) (input : W) (s : History) (n : ℕ)
    (clean : s.publicLog=[]) :
    let raw := wire enc (left e (a+u) x (e (b+t)) (e y)) []
    (runs p raw make A input s n).toOuterMeasure {r | r.1∈r.2.guesses}≤
      score p raw make A input s n (solve read (a+u) (e (b+t)) (e y) (t • e x)) (e (x*b)) := by
  intro raw
  exact bound _ _ _ _ _ _ _ clean _ _ (blinded e enc read codec a u x b t y)

end Foundations.AKEROMDHBound
