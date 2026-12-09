import Definitions.Def_Foundations_IDRepeatedGuess
/-! # A deterministic marked index attaining the average success -/
namespace Foundations.IDFiniteScore
open Cslib
open scoped ENNReal
theorem select {n : ℕ} [NeZero n] (f : Fin n → PMF Bool) :
    ∃ j,(Probability.PMF.uniformOfFintype (Fin n)).bind f true≤f j true := by
  let U := Probability.PMF.uniformOfFintype (Fin n)
  obtain ⟨j,_,best⟩ := Finset.exists_max_image Finset.univ (fun i => f i true) Finset.univ_nonempty
  refine ⟨j,?_⟩
  change U.bind f true≤f j true
  rw [PMF.bind_apply]
  calc
    _ ≤ ∑' i,U i*(f j true) := ENNReal.tsum_le_tsum (fun i => mul_le_mul_right (best i (Finset.mem_univ i)) (U i))
    _ = f j true := by rw [ENNReal.tsum_mul_right,U.tsum_coe,one_mul]
end Foundations.IDFiniteScore
