import Definitions.Def_LatticeAttack_Research_Wall1_RawTripleLogDefect

set_option autoImplicit true

/-! A pairwise-independent triple defect is bounded by the square of a marginal bound. -/
noncomputable section
namespace SigabaNeo.Wall1.TripleHitSeries
open Finset AffineGraphMoments
open scoped Classical
variable {Ω : Type*} [Fintype Ω]

theorem eventProbability_nonneg (P : Ω → Prop) : 0 ≤ eventProbability P := by
  unfold eventProbability average
  positivity

theorem eventProbability_mono (P Q : Ω → Prop) (h : ∀ x, P x → Q x) :
    eventProbability P ≤ eventProbability Q := by
  unfold eventProbability average
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp_all

theorem triple_defect_abs_le_square (P Q R : Ω → Prop) (ρ : ℝ)
    (hρ : ρ ≤ 1)
    (hP : eventProbability P ≤ ρ) (hQ : eventProbability Q ≤ ρ)
    (hR : eventProbability R ≤ ρ)
    (hPQ : eventProbability (fun x ↦ P x ∧ Q x) = eventProbability P * eventProbability Q) :
    |eventProbability (fun x ↦ P x ∧ Q x ∧ R x) -
      eventProbability P * eventProbability Q * eventProbability R| ≤ ρ^2 := by
  have hp0 := eventProbability_nonneg P
  have hq0 := eventProbability_nonneg Q
  have hr0 := eventProbability_nonneg R
  have hρ0 : 0 ≤ ρ := hp0.trans hP
  have hpq : eventProbability P * eventProbability Q ≤ ρ^2 := by
    simpa only [pow_two] using mul_le_mul hP hQ hq0 hρ0
  have ht := eventProbability_mono (fun x ↦ P x ∧ Q x ∧ R x)
    (fun x ↦ P x ∧ Q x) (fun _ h ↦ ⟨h.1,h.2.1⟩)
  rw [hPQ] at ht
  have ht0 := eventProbability_nonneg (fun x ↦ P x ∧ Q x ∧ R x)
  have hprod0 := mul_nonneg (mul_nonneg hp0 hq0) hr0
  have hprod : eventProbability P * eventProbability Q * eventProbability R ≤ ρ^2 := by
    calc
      _ ≤ eventProbability P * eventProbability Q * 1 :=
        mul_le_mul_of_nonneg_left (hR.trans hρ) (mul_nonneg hp0 hq0)
      _ ≤ _ := by simpa using hpq
  rw [abs_le]
  constructor <;> linarith

end SigabaNeo.Wall1.TripleHitSeries
namespace SigabaNeo.Wall1.SlackMomentCertificate
open RawPrefixOccupancy CenteredPrefixOccupancy ControlledPlane TerminalProjection
open TripleHitSeries

theorem slack_inputHitProbability_le_numeric (s : Fin 119 → ℤ) :
    inputHitProbability (by decide : 119 ≤ 512) (centeredBall 119 slackRadius) s ≤
      (9 : ℝ)/10^300 := by
  apply le_trans _ slackFiberUpper_le_numeric
  rw [inputHitProbability_eq_fiber _ _
    (fun z hz ↦ ((mem_centeredBall slackRadius z).mp hz).1)]
  have hc : (Fintype.card Column : ℝ) = (3329 : ℝ)^400 := by
    simp only [Column, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [hc]
  exact div_le_div_of_nonneg_right (centeredBall_inputFiber_upper 119 slackRadius s)
    (by positivity)

def slackTripleDefect (s t u : Fin 119 → ℤ) : ℝ :=
  eventProbability (fun p : Sample × Column ↦
    inputHit (by decide : 119 ≤ 512) (centeredBall 119 slackRadius) p.1 p.2 s ∧
    inputHit (by decide : 119 ≤ 512) (centeredBall 119 slackRadius) p.1 p.2 t ∧
    inputHit (by decide : 119 ≤ 512) (centeredBall 119 slackRadius) p.1 p.2 u) -
    inputHitProbability (by decide : 119 ≤ 512) (centeredBall 119 slackRadius) s *
    inputHitProbability (by decide : 119 ≤ 512) (centeredBall 119 slackRadius) t *
    inputHitProbability (by decide : 119 ≤ 512) (centeredBall 119 slackRadius) u

/-- One independent pair suffices for the uniform pointwise triple-defect bound. -/
theorem slackTripleDefect_abs_le_numeric (s t u : Fin 119 → ℤ)
    (hs : ∀ i, -1664 ≤ s i ∧ s i ≤ 1664)
    (ht : ∀ i, -1664 ≤ t i ∧ t i ≤ 1664) (hst : s ≠ t) :
    |slackTripleDefect s t u| ≤ ((9 : ℝ)/10^300)^2 := by
  exact triple_defect_abs_le_square
    (fun p : Sample × Column ↦ inputHit (by decide : 119 ≤ 512)
      (centeredBall 119 slackRadius) p.1 p.2 s)
    (fun p : Sample × Column ↦ inputHit (by decide : 119 ≤ 512)
      (centeredBall 119 slackRadius) p.1 p.2 t)
    (fun p : Sample × Column ↦ inputHit (by decide : 119 ≤ 512)
      (centeredBall 119 slackRadius) p.1 p.2 u)
    (9/10^300) (by set_option exponentiation.threshold 2048 in norm_num)
    (slack_inputHitProbability_le_numeric s)
    (slack_inputHitProbability_le_numeric t)
    (slack_inputHitProbability_le_numeric u)
    (inputHit_pair_probability (by decide : 119 ≤ 512) (centeredBall 119 slackRadius)
      s t hs ht hst)

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.TripleHitSeries.triple_defect_abs_le_square
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slackTripleDefect_abs_le_numeric
