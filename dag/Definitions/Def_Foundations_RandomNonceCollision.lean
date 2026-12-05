import Definitions.Def_Foundations_NonceMaskReduction
import CslibFrontier.Probability.IID.Distinct
import CslibFrontier.Probability.StatisticalDistance.Event

/-! Replacing the keys at random public nonces by independent keys. This
joint distance bound allows any adaptive postprocessing of the sampled data. -/
namespace Foundations.RandomNonceCollision
open Cslib Probability.PMF
abbrev Nonces (v Q : ℕ) := Fin Q → BitString v
abbrev Keys (k Q : ℕ) := Fin Q → BitString k

noncomputable def scheduled (v k Q : ℕ) (xs : Nonces v Q) : PMF (Keys k Q) :=
  (uniformOfFintype (PRF.Funs v k)).map (fun f i => f (xs i))

noncomputable def joint (v k Q : ℕ) (fresh : Bool) : PMF (Nonces v Q × Keys k Q) :=
  (iid (uniformOfFintype (BitString v)) Q).bind fun xs =>
    ((if fresh then uniformOfFintype (Keys k Q) else scheduled v k Q xs).map (xs,·))

theorem bound (v k Q : ℕ) : dist (joint v k Q false) (joint v k Q true) ≤ (Q.choose 2 : ℝ)/(2^v) := by
  classical
  let D := iid (uniformOfFintype (BitString v)) Q
  have hil : dist (joint v k Q false) (joint v k Q true) ≤
      (D.toOuterMeasure {xs | ¬ Function.Injective xs}).toReal := by
    rw [joint,joint]
    simp only [Bool.false_eq_true,ite_false,ite_true,dist_bind_pair,toOuterMeasure_apply_toReal]
    apply Finset.sum_le_sum
    intro xs _
    by_cases h : Function.Injective xs
    · have g : scheduled v k Q xs = uniformOfFintype (Keys k Q) :=
        uniformOfFintype_pi_map_comp_embedding (⟨xs,h⟩ : Fin Q ↪ BitString v)
      simp [g,h]
    · simp only [Set.mem_setOf_eq,h,not_false_eq_true,ite_true]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (dist_le_one (scheduled v k Q xs) (uniformOfFintype (Keys k Q))) (ENNReal.toReal_nonneg (a := D xs))
  apply hil.trans
  simpa only [div_eq_mul_inv] using iid_not_injective_le_of_mass_le (uniformOfFintype (BitString v)) Q
    (bound := (2^v : ℝ)⁻¹) (fun x => by simp [BitString,Fintype.card_fun])

theorem observe (v k Q : ℕ) (A : Nonces v Q × Keys k Q → PMF Bool) :
    |(((joint v k Q false).bind A) true).toReal-(((joint v k Q true).bind A) true).toReal| ≤
      (Q.choose 2 : ℝ)/(2^v) :=
  (abs_bind_apply_toReal_sub_le_dist _ _ A true).trans (bound ..)

end Foundations.RandomNonceCollision
