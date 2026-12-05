import Definitions.Def_Foundations_ThresholdGSBlameGame

open Foundations
open Foundations.ThresholdGSBlameGame
open SigabaNeo Cslib Probability ThresholdGSValidation ThresholdGSSoundness ThresholdGSBlameSim
open ThresholdElGamalFull (power)
open Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal
variable {q N : ℕ} [Fact q.Prime] {G M P : Type} [CommGroup G] [DecidableEq G]
variable (p : Shamir.Params (ZMod q) (Fin N)) (a : ZMod q) (r : Shamir.Randomness p)
variable (g : G) (verify : G → G → G → P → Bool)
open Foundations.ThresholdGSBlameGame

theorem solution {ops : ℕ} {σ : Type} (A : Machine ops) (hg : Function.Injective (power (q:=q) g))
    (order : ∀ v : G,v^q=1)
    (generate : Fin ops × List Bool → σ → PMF (Query p G M P × σ))
    (encode : (t : Query p G M P) → Sum (Finset t.coalition) (Option M) → List Bool)
    (ε : ℝ≥0∞) (bound : ∀ u s, (generate u s).toOuterMeasure {z | forged p a r g verify z.1} ≤ ε)
    (w : List Bool) (s : σ) :
    let O (finish : (t : Query p G M P) → Sum (Finset t.coalition) (Option M)) :=
      fun u st => (generate u st).map (fun z => (encode z.1 (finish z.1),z.2))
    CloseTo (A.runWith (O (real p a r g verify)) w s) (A.runWith (O (ideal p a r g verify)) w s) (A.time*ε) := by
  apply Foundations.ThresholdGSBlameGame.adaptive (A:=A) (hg:=hg) (order:=order) (generate:=generate) (encode:=encode) (ε:=ε) (bound:=bound) (w:=w) (s:=s) <;> assumption
