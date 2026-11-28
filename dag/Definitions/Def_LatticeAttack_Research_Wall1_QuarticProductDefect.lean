import Definitions.Def_LatticeAttack_Research_Wall1_FourLogRecurrence

set_option autoImplicit true

/-! Cancellation-preserving product defect for four pairwise-independent indicators. -/
namespace SigabaNeo.Wall1.QuarticProductDefect

set_option maxHeartbeats 4000000 in
/-- dᵢ is the triple defect omitting input i; e is the connected fourth defect.
The identity is algebraic and does not assume these parameters are probabilities. -/
theorem product_defect {R : Type*} [CommRing R]
    (x p₁ p₂ p₃ p₄ d₁ d₂ d₃ d₄ e : R) :
    let A₁ := 1+p₁*x
    let A₂ := 1+p₂*x
    let A₃ := 1+p₃*x
    let A₄ := 1+p₄*x
    let B := A₁*A₂*A₃*A₄
    let F := B + x^3*(d₁+d₂+d₃+d₄) + x^4*(e+p₁*d₁+p₂*d₂+p₃*d₃+p₄*d₄)
    let G₁ := A₂*A₃*A₄+d₁*x^3
    let G₂ := A₁*A₃*A₄+d₂*x^3
    let G₃ := A₁*A₂*A₄+d₃*x^3
    let G₄ := A₁*A₂*A₃+d₄*x^3
    F*B^2-G₁*G₂*G₃*G₄ =
      x^4 * (B^2*e - x^2*B*
        (d₁*d₂*A₁*A₂+d₁*d₃*A₁*A₃+d₁*d₄*A₁*A₄+
         d₂*d₃*A₂*A₃+d₂*d₄*A₂*A₄+d₃*d₄*A₃*A₄) -
        x^5*(d₁*d₂*d₃*A₁*A₂*A₃+d₁*d₂*d₄*A₁*A₂*A₄+
              d₁*d₃*d₄*A₁*A₃*A₄+d₂*d₃*d₄*A₂*A₃*A₄) -
        x^8*d₁*d₂*d₃*d₄) := by
  dsimp only
  ring

end SigabaNeo.Wall1.QuarticProductDefect

noncomputable section
namespace SigabaNeo.Wall1.FourLogRecurrence
open PowerSeries ExponentialCoefficientRecurrence

/-- Convert the corrected log into a two-product log difference before bounding errors. -/
theorem correction_eq_product_log_difference (F B G₁ G₂ G₃ G₄ : PowerSeries ℝ)
    (hF : constantCoeff F = 1) (hB : constantCoeff B = 1)
    (h₁ : constantCoeff G₁ = 1) (h₂ : constantCoeff G₂ = 1)
    (h₃ : constantCoeff G₃ = 1) (h₄ : constantCoeff G₄ = 1) :
    correction F B G₁ G₂ G₃ G₄ = logOf (F*B^2) - logOf (G₁*G₂*G₃*G₄) := by
  rw [pow_two, logOf_mul_normalized F (B*B) hF (by simp [hB]),
    logOf_mul_normalized B B hB hB,
    logOf_mul_normalized (G₁*G₂*G₃) G₄ (by simp [h₁,h₂,h₃]) h₄,
    logOf_mul_normalized (G₁*G₂) G₃ (by simp [h₁,h₂]) h₃,
    logOf_mul_normalized G₁ G₂ h₁ h₂]
  unfold correction
  ring

/-- The derivative numerator depends only on the product defect and its derivative. -/
theorem log_difference_derivative_of_defect (U V E : PowerSeries ℝ)
    (hU : constantCoeff U = 1) (hV : constantCoeff V = 1) (hE : U-V = E) :
    derivative (logOf U-logOf V) * (U*V) = derivative E*V - derivative V*E := by
  have hu := derivative_logOf_mul U hU
  have hv := derivative_logOf_mul V hV
  rw [map_sub]
  calc
    _ = (derivative (logOf U)*U)*V - (derivative (logOf V)*V)*U := by ring
    _ = derivative U*V - derivative V*U := by rw [hu,hv]
    _ = _ := by rw [← hE, map_sub]; ring

/-- Specialized to the four-input corrected logarithm, with its exact product defect retained. -/
theorem correction_derivative_of_product_defect
    (F B G₁ G₂ G₃ G₄ E : PowerSeries ℝ)
    (hF : constantCoeff F = 1) (hB : constantCoeff B = 1)
    (h₁ : constantCoeff G₁ = 1) (h₂ : constantCoeff G₂ = 1)
    (h₃ : constantCoeff G₃ = 1) (h₄ : constantCoeff G₄ = 1)
    (hE : F*B^2-G₁*G₂*G₃*G₄ = E) :
    derivative (correction F B G₁ G₂ G₃ G₄) *
        ((F*B^2)*(G₁*G₂*G₃*G₄)) =
      derivative E*(G₁*G₂*G₃*G₄) - derivative (G₁*G₂*G₃*G₄)*E := by
  rw [correction_eq_product_log_difference F B G₁ G₂ G₃ G₄ hF hB h₁ h₂ h₃ h₄]
  exact log_difference_derivative_of_defect _ _ E
    (by simp [hF,hB]) (by simp [h₁,h₂,h₃,h₄]) hE

end SigabaNeo.Wall1.FourLogRecurrence
#print axioms SigabaNeo.Wall1.QuarticProductDefect.product_defect
#print axioms SigabaNeo.Wall1.FourLogRecurrence.correction_eq_product_log_difference

#print axioms SigabaNeo.Wall1.FourLogRecurrence.correction_derivative_of_product_defect
