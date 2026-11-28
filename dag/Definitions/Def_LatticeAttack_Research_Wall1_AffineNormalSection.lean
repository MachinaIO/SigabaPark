import Definitions.Def_LatticeAttack_Research_Wall1_AffineNormalTheta
import Definitions.Def_LatticeAttack_Research_Wall1_ThetaElementaryBounds

set_option autoImplicit true

/-! Explicit elementary bounds for the integer-normal Gaussian sections. -/
noncomputable section
namespace SigabaNeo.Wall1.AffineTripleChernoff

def thetaGeometricBound (x : ℝ) : ℝ :=
  1 + 2 * Real.exp (-x) / (1 - Real.exp (-3*x))

/-- Choose the sharper direct or Poisson-reflected geometric bound. -/
def sectionTailBound (x : ℝ) : ℝ :=
  min (thetaGeometricBound x)
    (Real.sqrt (Real.pi/x) * thetaGeometricBound (Real.pi^2/x))

def normalSectionBound (β D : ℝ) : ℝ :=
  (1 + Real.sqrt (Real.pi/(3*β))) * (1 + Real.sqrt (Real.pi/(β*D/3))) *
    sectionTailBound (β*(3329:ℝ)^2/D)

theorem thetaFactor_le_sectionTail {x : ℝ} (hx : 0 < x) :
    thetaFactor x ≤ sectionTailBound x := by
  exact le_min (thetaFactor_le_geometric hx) (thetaFactor_le_reflected_geometric hx)

theorem theta_product_le_section (β D : ℝ) (hβ : 0 < β) (hD : 0 < D) :
    thetaFactor (3*β) * thetaFactor (β*D/3) * thetaFactor (β*(3329:ℝ)^2/D) ≤
      normalSectionBound β D := by
  have h1 := thetaFactor_le_one_add_sqrt (by positivity : 0 < 3*β)
  have h2 := thetaFactor_le_one_add_sqrt (by positivity : 0 < β*D/3)
  have h3 := thetaFactor_le_sectionTail (by positivity : 0 < β*(3329:ℝ)^2/D)
  have hθ (x : ℝ) : 0 ≤ thetaFactor x := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  unfold normalSectionBound
  exact mul_le_mul (mul_le_mul h1 h2 (hθ _) (by positivity)) h3
    (hθ _) (by positivity)

/-- Elementary section estimate for the actual finite normal alphabet. -/
theorem normalPartition_le_section (u v w : ℤ) (β : ℝ)
    (hs : u+v+w=0) (hg : Int.gcd u v=1) (hβ : 0 < β)
    (hD : 0 < (u : ℝ)^2 + (v : ℝ)^2 + (w : ℝ)^2) :
    normalPartition u v w β ≤
      normalSectionBound β ((u : ℝ)^2 + (v : ℝ)^2 + (w : ℝ)^2) := by
  exact (normalPartition_le_theta_product u v w β hs hg hβ hD).trans
    (theta_product_le_section β _ hβ hD)

end SigabaNeo.Wall1.AffineTripleChernoff
#print axioms SigabaNeo.Wall1.AffineTripleChernoff.normalPartition_le_section
