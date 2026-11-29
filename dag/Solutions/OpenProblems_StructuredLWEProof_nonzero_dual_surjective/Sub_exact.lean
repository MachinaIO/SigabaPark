import Definitions.Def_Open_StructuredLWEProof

open OpenProblems.StructuredLWEProof

theorem solution
    {q m : ℕ} [Fact (Nat.Prime q)]
    (v : Fin m → ZMod q) (hv : isNonzeroRow v) :
    Function.Surjective (fun z : Fin m → ZMod q => linearMapEval v z) := by
  rcases hv with ⟨j0, hj0⟩
  intro y
  refine ⟨fun j => if j = j0 then y * (v j0)⁻¹ else 0, ?_⟩
  unfold linearMapEval
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_left_comm, mul_inv_cancel₀ hj0, mul_one]
