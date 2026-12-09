import Definitions.Def_Foundations_SigmaSelection

/-! # Forking after concurrent witness-independent probing
Conditioned on a public key, the probe output is the private state for a
single-verifier impersonation. The inverter keeps that state across both challenges.
It tests whether the extracted witness has a different label from the secret one.
-/
namespace Foundations.SigmaActiveFork
open Cslib Probability SigmaCompose SigmaImpersonation SigmaSelection
open scoped ENNReal
variable {C X Y T Z S I : Type} [Fintype C] [Nonempty C] [DecidableEq C]
variable [Fintype I] [Nonempty I] [DecidableEq I]
variable (P : Protocol C X Y T Z) (A : Adversary C Y T Z S 1)
variable (y : Y) (probe : I → PMF S) (label : X → I)

noncomputable def replay (i : I) :=
  (Forking.fork ((probe i).map (y,·)) (run P A)).map (recover (r:=1) P)
open Classical in
noncomputable def readLabel (o : Option (Y × X)) :=
  o.bind fun a => if P.rel a.2 a.1 then some (label a.2) else none

theorem read_valid (o : Option (Y × X)) :
    (readLabel P label o).isSome = win P o := by
  classical
  cases o with
  | none => rfl
  | some a => by_cases h : P.rel a.2 a.1 <;> simp [readLabel,win,h]

theorem reduction (hs : P.Sound) (i₀ : I) (hi : ∀ i,probe i=probe i₀) :
    let ε := (Forking.accept ((probe i₀).map (y,·)) (run P A) true).toReal
    (ε^2 - ε / Fintype.card C)*(factor (I:=I) false).toReal ≤
      (trial (replay P A y probe) (readLabel P label) false true).toReal := by
  dsimp only
  have ind : ∀ i,replay P A y probe i=replay P A y probe i₀ := by
    intro i
    simp only [replay,hi i]
  rw [independent_trial _ i₀ ind,ENNReal.toReal_mul]
  simp only [read_valid]
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  simpa [replay] using tight P A hs ((probe i₀).map (y,·))

set_option maxHeartbeats 600000 in
open SigabaNeo in
theorem concurrent (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (wi : SigmaProtocol.WitnessIndependent R p J) (M : Machine 2) (u : R.Y)
    (w : I → R.X) (hw : ∀ i,R.rel (w i) u) (i₀ : I)
    (P' : Protocol C X R.Y T Z) (A' : Adversary C R.Y T Z (List Bool) 1) (hs : P'.Sound) :
    let probe' := fun i => SigmaProtocol.wiOutput R p J M (w i) u
    let ε := (Forking.accept ((probe' i₀).map (u,·)) (run P' A') true).toReal
    (ε^2 - ε / Fintype.card C)*(factor (I:=I) false).toReal ≤
      (trial (replay P' A' u probe') (readLabel P' label) false true).toReal :=
  reduction P' A' u (fun i => SigmaProtocol.wiOutput R p J M (w i) u) label hs i₀ (fun i => wi M u (w i) (w i₀) (hw i) (hw i₀))

/-- Distinct second coordinates in two representations of a public group element
give the discrete logarithm of the second base relative to the first. -/
theorem representation_log {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    (g h : G) (gen : Function.Injective (fun a : F => a • g))
    (d a b a' b' : F) (hd : d • g = h)
    (collision : a • g + b • h = a' • g + b' • h) (hne : b ≠ b') :
    ((a-a')/(b'-b)) • g = h := by
  subst h
  simp only [smul_smul,←add_smul] at collision
  rw [okamoto_collision (y:=a'+b'*d) (gen collision) rfl hne]

end Foundations.SigmaActiveFork
