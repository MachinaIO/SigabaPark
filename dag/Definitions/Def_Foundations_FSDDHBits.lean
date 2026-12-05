import Definitions.Def_Foundations_FSDDHAdvantage

/-! # Uniform DDH bit bound for the native ElGamal challenge stages
The two real-vs-random tests have a common ideal output law. Combining their
squared gains incurs a factor four with both costs bounded by the same
polynomial, or two bits in the stable cost-over-squared-advantage measure. -/
namespace Foundations.FSDDHBits
open Cslib SigabaNeo DLog FSDDHMachine FSDDHExperiment
theorem accept (P : ZpParams) (z : ℕ) (M D : Machine) (b : Bool) (μ : PMF W) :
    ((decision P z M D b μ) true).toReal=(driver P z b M D).M.acceptProb μ := by
  rw [decision,← PMF.map_bind,← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  unfold Machine.acceptProb
  rw [← PMF.toOuterMeasure_apply_singleton]
  congr 2
  ext w;simp

theorem uniform : ∃ C d : ℕ, ∀ (P : ZpParams) (z k : ℕ) (M D : Machine) (messages : Messages P),
    P.Valid → Ready P M messages → Fits P z messages → DLog.ddh.HardAt P k →
    IndistBits k (4*(C*(P.width+z+M.cost+D.cost+1)^d))
      ((FSElGamalDDH.real P messages (next P D) false) true).toReal
      ((FSElGamalDDH.real P messages (next P D) true) true).toReal := by
  obtain ⟨C,d,cost⟩ := FSDDHCost.uniform
  refine ⟨C,d,?_⟩
  intro P z k M D messages hv ready fits hard
  let B := fun b => (driver P z b M D).M
  let X := fun b => (B b).acceptProb P.desc.ddhReal
  let Z := (B false).acceptProb P.desc.ddhIdeal
  let F := C*(P.width+z+M.cost+D.cost+1)^d
  have eq : (B true).acceptProb P.desc.ddhIdeal=Z := by
    rw [←accept,←erased P z M D messages hv ready fits,accept]
  have hc (b : Bool) : ((B b).cost : ℝ)≤F := by exact_mod_cast cost ⟨P,z,b,M,D⟩
  have l : (2:ℝ)^k*(X false-Z)^2≤F := (hard (B false)).trans (hc false)
  have r := (hard (B true)).trans (hc true)
  change (2:ℝ)^k*(X true-(B true).acceptProb P.desc.ddhIdeal)^2≤F at r
  rw [eq] at r
  rw [← real P z M D messages hv ready fits false,← real P z M D messages hv ready fits true,accept,accept]
  change (2:ℝ)^k*(X false-X true)^2≤((4*F : ℕ) : ℝ)
  push_cast
  have e := mul_nonneg (show 0≤(2:ℝ)^k by positivity) (sq_nonneg ((X false-Z)+(X true-Z)))
  nlinarith
end Foundations.FSDDHBits
