import Definitions.Def_LatticeAttack_Research_Wall1_HigherFourierRelation
import Definitions.Def_LatticeAttack_Research_Wall1_PeriodizedGaussianRelation

set_option autoImplicit true

/-! Coefficient-uniform Gaussian comparison in every positive even arity. -/
noncomputable section
namespace SigabaNeo.Wall1.PeriodizedGaussianRelation
open FiniteFourierRelation
variable {q h : ℕ} [NeZero q] [Fact q.Prime]

/-- The actual periodized integer Gaussian satisfies the general even-arity comparison. -/
theorem gaussian_higher_relation_le_equal (hh : 0 < h) (he : Even h) (β : ℝ)
    (a : Fin h → ZMod q) (ha : ∀ i, a i ≠ 0) (s : ZMod q) :
    realHigherRelation (weight β) a s ≤
      realHigherRelation (weight (q := q) β) (fun _ : Fin h ↦ 1) 0 :=
  realHigherRelation_le_equal hh he (weight β) (weight_even β) (weight_nonneg β) a ha s

end SigabaNeo.Wall1.PeriodizedGaussianRelation
#print axioms SigabaNeo.Wall1.PeriodizedGaussianRelation.gaussian_higher_relation_le_equal
