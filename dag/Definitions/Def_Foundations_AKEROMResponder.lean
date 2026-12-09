import Definitions.Def_Foundations_AKEROMDHBound

/-! # Right-role authentication and secrecy extraction for AKE5 and AKE6
The right role knows its static scalar. The reader removes its contribution
from the mixed coordinate and corrects the peer's blinding term. The secrecy
reader instead selects the ephemeral coordinate directly. Both readers consume
a single serialized public ROM query in the existing adaptive observer game.
-/
namespace Foundations.AKEROMResponder
open SigabaNeo Cslib Cslib.Probability.PMF AKEPartner AKEROMInputs AKEPublicROQuery AKEROMTargetHost
open AKEROMCompletionLoss AKEROMDHBound
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

def ephemeral (read : W → Option G) (raw : W) : Option G := do
  let _::d::_ := AKEPublicClassifier.scan [] raw | none
  read d

theorem response (e : ZMod q ≃ₗ[ZMod q] G) (enc : G → W) (read : W → Option G)
    (codec : ∀ z,read (enc z)=some z) (a u x b t y : ZMod q) (ids : List W) :
    solve read (b+t) (e (a+u)) (e x) (u • e y)
      (wire enc (left e (a+u) x (e (b+t)) (e y)) ids)=some (e (a*y)) := by
  have linear (i j : ZMod q) : i • e j=e (i*j) := by rw [←e.map_smul];rfl
  simp only [solve,wire,AKEPublicClassifier.parse,left,List.cons_append,List.nil_append,codec,
    ←e.map_add,linear,Option.bind_some,bind,pure,Option.pure_def]
  apply congrArg some
  apply e.symm.injective
  simp [crossTerm,smul_eq_mul]
  ring

theorem secrecy (e : ZMod q ≃ₗ[ZMod q] G) (enc : G → W) (read : W → Option G)
    (codec : ∀ z,read (enc z)=some z) (a x b y : ZMod q) (ids : List W) :
    ephemeral read (wire enc (left e a x (e b) (e y)) ids)=some (e (x*y)) := by
  have linear : x • e y=e (x*y) := by rw [←e.map_smul];rfl
  simp [ephemeral,wire,left,AKEPublicClassifier.parse,codec,linear]

theorem authentication_bound (e : ZMod q ≃ₗ[ZMod q] G) (enc : G → W) (read : W → Option G)
    (codec : ∀ z,read (enc z)=some z) (a u x b t y : ZMod q) (ids : List W)
    (p : ROM.Params) (make : W → W) (A : Machine 2) (input : W) (s : History) (n : ℕ)
    (clean : s.publicLog=[]) :
    let raw := wire enc (left e (a+u) x (e (b+t)) (e y)) ids
    (runs p raw make A input s n).toOuterMeasure {r | r.1∈r.2.guesses}≤
      score p raw make A input s n (solve read (b+t) (e (a+u)) (e x) (u • e y)) (e (a*y)) := by
  intro raw
  exact bound _ _ _ _ _ _ _ clean _ _ (response e enc read codec a u x b t y ids)

theorem ephemeral_bound (e : ZMod q ≃ₗ[ZMod q] G) (enc : G → W) (read : W → Option G)
    (codec : ∀ z,read (enc z)=some z) (a x b y : ZMod q) (ids : List W)
    (p : ROM.Params) (make : W → W) (A : Machine 2) (input : W) (s : History) (n : ℕ)
    (clean : s.publicLog=[]) :
    let raw := wire enc (left e a x (e b) (e y)) ids
    (runs p raw make A input s n).toOuterMeasure {r | r.1∈r.2.guesses}≤
      score p raw make A input s n (ephemeral read) (e (x*y)) := by
  intro raw
  exact bound _ _ _ _ _ _ _ clean _ _ (secrecy e enc read codec a x b y ids)

end Foundations.AKEROMResponder
