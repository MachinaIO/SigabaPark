import Definitions.Def_LatticeAttack_Research_Wall1_PeriodizedGaussianRelation

/-! One-dimensional Poisson formula for each residue class. -/
set_option autoImplicit false
noncomputable section
namespace SigabaNeo.Wall1.PeriodizedGaussianRelation
open Real
variable {q : ℕ} [NeZero q]

/-- Every lift of a residue is uniquely its canonical representative plus q times an integer. -/
def residueLiftEquiv (r : ZMod q) : ℤ ≃ {z : ℤ // (z : ZMod q) = r} :=
  Equiv.ofBijective (fun k ↦ ⟨(r.val : ℤ) + (q : ℤ)*k, by simp⟩) (by
    constructor
    · intro k l h
      have he := congrArg Subtype.val h
      have hq : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
      exact mul_left_cancel₀ hq (add_left_cancel he)
    · intro z
      have hd : (q : ℤ) ∣ z.val - (r.val : ℤ) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
        simp [z.property]
      obtain ⟨k,hk⟩ := hd
      exact ⟨k, Subtype.ext (by dsimp; omega)⟩)

/-- Periodized residue mass as a shifted one-dimensional Gaussian theta sum. -/
theorem weight_eq_shifted_theta {β : ℝ} (hβ : 0 < β) (r : ZMod q) :
    weight β r = theta1 (sqrt (Real.pi / (β*(q : ℝ)^2))) ((r.val : ℝ)/(q : ℝ)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hs : (sqrt (Real.pi/(β*(q : ℝ)^2)))^2 = Real.pi/(β*(q : ℝ)^2) :=
    sq_sqrt (by positivity)
  unfold weight theta1
  rw [← (residueLiftEquiv r).tsum_eq]
  apply tsum_congr
  intro k
  change exp (-β * (((r.val : ℤ) + (q : ℤ)*k : ℤ) : ℝ)^2) = _
  rw [hs]
  congr 1
  push_cast
  field_simp
  <;> ring

/-- Exact Poisson expansion of the residue mass, with its q-normalization explicit. -/
theorem weight_poisson {β : ℝ} (hβ : 0 < β) (r : ZMod q) :
    weight β r = sqrt (Real.pi/(β*(q : ℝ)^2)) *
      ∑' k : ℤ, exp (-(Real.pi^2/(β*(q : ℝ)^2)) * (k : ℝ)^2) *
        cos (2*Real.pi*k*((r.val : ℝ)/(q : ℝ))) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [weight_eq_shifted_theta hβ r, theta1_poisson (by positivity)]
  congr 1
  apply tsum_congr
  intro k
  rw [sq_sqrt (by positivity : 0 ≤ Real.pi/(β*(q : ℝ)^2))]
  congr 2
  ring

end SigabaNeo.Wall1.PeriodizedGaussianRelation
#print axioms SigabaNeo.Wall1.PeriodizedGaussianRelation.weight_eq_shifted_theta
#print axioms SigabaNeo.Wall1.PeriodizedGaussianRelation.weight_poisson
