import Definitions.Def_Foundations_SigmaImpersonation
import Definitions.Def_Foundations_Sigma
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Bool

/-! # Guessing a verifier and separating the hidden witness

Lemma 19.6 and the witness-independence steps in Theorems 19.22–19.23 (Boneh–Shoup,
pp. 764, 793–795). The same uniform-index calculation handles both the selected
verifier and the branch complementary to the real prover's witness. Okamoto's
representation collision gives the discrete logarithm by a field division.
-/
namespace Foundations.SigmaSelection
open Cslib
open scoped ENNReal
variable {I O : Type} [Fintype I] [Nonempty I] [DecidableEq I]

def test (hit : Bool) (i : I) (a : Option I) := a.any fun j => if hit then decide (i=j) else !(decide (i=j))
noncomputable def factor (hit : Bool) : ℝ≥0∞ := if hit then (Fintype.card I : ℝ≥0∞)⁻¹ else 1-(Fintype.card I : ℝ≥0∞)⁻¹

theorem test_prob (hit : Bool) (a : Option I) :
    ((Probability.PMF.uniformOfFintype I).map (fun i => test hit i a) true) =
    PMF.pure a.isSome true * factor (I:=I) hit := by
  classical
  cases a with
  | none => simp [test,PMF.map_const]
  | some j =>
    cases hit with
    | false =>
      simp only [test,Option.any_some,Bool.false_eq_true,ite_false,Option.isSome_some,PMF.pure_apply_self,one_mul,factor]
      rw [Probability.PMF.map_not_true,Probability.PMF.map_decide_eq_apply_true,Probability.PMF.uniformOfFintype_apply]
    | true => simp [test,factor,Probability.PMF.map_decide_eq_apply_true,Probability.PMF.uniformOfFintype_apply]

noncomputable def trial (D : I → PMF O) (pick : O → Option I) (hit : Bool) :=
  (Probability.PMF.uniformOfFintype I).bind fun i => (D i).map fun o => test hit i (pick o)

theorem independent_trial (D : I → PMF O) (i₀ : I) (ind : ∀ i,D i=D i₀)
    (pick : O → Option I) (hit : Bool) :
    trial D pick hit true = ((D i₀).map (fun o => (pick o).isSome) true)*factor (I:=I) hit := by
  unfold trial
  have eq : D = fun _ => D i₀ := funext ind
  conv_lhs => rw [eq]
  simp only [← PMF.bind_pure_comp]
  rw [PMF.bind_comm,PMF.bind_apply,PMF.bind_apply,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro o
  rw [mul_assoc]
  exact congrArg ((D i₀ o)*·) (test_prob hit (pick o))

/-- The verifier guessed by the wrapper is sampled independently of a faithful
simulation of all the other verifier replies. -/
theorem guess (D : PMF O) (pick : O → Option I) (i₀ : I) :
    trial (fun _ => D) pick true true = (D.map (fun o => (pick o).isSome) true)/(Fintype.card I) := by
  exact independent_trial (fun _ => D) i₀ (fun _ => rfl) pick true

open SigabaNeo in
theorem active_separation (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (wi : SigmaProtocol.WitnessIndependent R p J) (A : Machine 2) (y : R.Y)
    (w : I → R.X) (valid : ∀ i,R.rel (w i) y) (i₀ : I) (pick : List Bool → Option I) :
    trial (fun i => SigmaProtocol.wiOutput R p J A (w i) y) pick false true =
      ((SigmaProtocol.wiOutput R p J A (w i₀) y).map (fun o => (pick o).isSome) true) *
        (1-(Fintype.card I : ℝ≥0∞)⁻¹) :=
  independent_trial _ i₀ (fun i => wi A y _ _ (valid i) (valid i₀)) pick false

theorem okamoto_collision {F : Type} [Field F] {h y a b a' b' : F}
    (first : a+b*h=y) (second : a'+b'*h=y) (different : b≠b') :
    (a-a')/(b'-b)=h := by
  apply (div_eq_iff (sub_ne_zero.mpr different.symm)).mpr
  linear_combination first - second
end Foundations.SigmaSelection
