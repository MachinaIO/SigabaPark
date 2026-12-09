import Definitions.Def_Foundations_ThresholdGSBlameSim
import Definitions.Def_Foundations_ThresholdGSSoundness
import Definitions.Def_Foundations_ThresholdAdaptivePrecision

/-! Pairing-free GS simulation with malicious decryptors. A transcript on
which ordinary decryption plus public blame gives a different result yields
a verified false DH proof by scanning that same coalition. The adaptive game
bounds the entire output and state by the per-query proof loss times the clock. -/
namespace Foundations.ThresholdGSBlameGame
open SigabaNeo Cslib Probability ThresholdGSValidation ThresholdGSSoundness ThresholdGSBlameSim
open ThresholdElGamalFull (power)
open Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal
variable {q N : ℕ} [Fact q.Prime] {G M P : Type} [CommGroup G] [DecidableEq G]
variable (p : Shamir.Params (ZMod q) (Fin N)) (a : ZMod q) (r : Shamir.Randomness p)
variable (g : G) (verify : G → G → G → P → Bool)

structure Query (p : Shamir.Params (ZMod q) (Fin N)) (G M P : Type) where
  validCt : Bool
  base : G
  decrypt : G → M
  coalition : Finset (Fin N)
  qualified : p.threshold<coalition.card
  shares : coalition → Report G P

noncomputable def real (t : Query p G M P) := combine p verify t.validCt (fun i => power g (Shamir.share p r a i))
  t.base t.decrypt t.coalition t.shares
noncomputable def ideal (t : Query p G M P) := simulate verify t.validCt (fun i => power g (Shamir.share p r a i))
  t.base t.coalition t.shares (regular t.validCt t.decrypt t.base a)
def forged (t : Query p G M P) :=
  falseProof (q:=q) verify g t.base (select verify g t.base (Shamir.share p r a) t.coalition t.shares)

theorem mismatch (hg : Function.Injective (power (q:=q) g)) (order : ∀ v : G,v^q=1)
    (t : Query p G M P) (diff : real p a r g verify t≠ideal p a r g verify t) : forged p a r g verify t := by
  have spec := select_spec verify g t.base hg (Shamir.share p r a) t.coalition t.shares
  apply spec.2
  intro h
  apply diff
  apply exact_view _ _ _ _ _ _ _ (order _) _ _ t.qualified
  intro j z π hz hv
  have hw := spec.1.mp h j
  simpa [wrong,hz,hv] using hw

theorem map_error {α β : Type} (μ : PMF α) (f h : α → β) (bad : Set α)
    (agree : ∀ a, a ∉ bad → f a=h a) : CloseTo (μ.map f) (μ.map h) (μ.toOuterMeasure bad) := by
  intro E
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  refine (μ.toOuterMeasure.mono (s₂:=(h ⁻¹' E) ∪ bad) ?_).trans (MeasureTheory.measure_union_le (μ:=μ.toOuterMeasure) _ _)
  intro a ha
  by_cases hh : a∈bad
  · exact Or.inr hh
  · apply Or.inl; change h a ∈ E; rw [← agree a hh]; exact ha

theorem adaptive {ops : ℕ} {σ : Type} (A : Machine ops) (hg : Function.Injective (power (q:=q) g))
    (order : ∀ v : G,v^q=1)
    (generate : Fin ops × List Bool → σ → PMF (Query p G M P × σ))
    (encode : (t : Query p G M P) → Sum (Finset t.coalition) (Option M) → List Bool)
    (ε : ℝ≥0∞) (bound : ∀ u s, (generate u s).toOuterMeasure {z | forged p a r g verify z.1} ≤ ε)
    (w : List Bool) (s : σ) :
    let O (finish : (t : Query p G M P) → Sum (Finset t.coalition) (Option M)) :=
      fun u st => (generate u st).map (fun z => (encode z.1 (finish z.1),z.2))
    CloseTo (A.runWith (O (real p a r g verify)) w s) (A.runWith (O (ideal p a r g verify)) w s) (A.time*ε) := by
  intro O
  apply ThresholdAdaptivePrecision.run
  intro u st
  apply (map_error (generate u st) _ _ {z | forged p a r g verify z.1} ?_).mono (bound u st)
  intro z hz
  have eq : real p a r g verify z.1=ideal p a r g verify z.1 := by
    by_contra h;exact hz (mismatch p a r g verify hg order _ h)
  simp only [eq]

end Foundations.ThresholdGSBlameGame
