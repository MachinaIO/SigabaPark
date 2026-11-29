import Definitions.Def_Open_StructuredLWEProof

open OpenProblems.StructuredLWEProof

theorem solution
    {q m : ℕ} [Fact (Nat.Prime q)]
    (v : Fin m → ZMod q) (hv : isNonzeroRow v) (y1 y2 : ZMod q) :
    (Finset.univ.filter (fun z : Fin m → ZMod q => linearMapEval v z = y1)).card =
    (Finset.univ.filter (fun z : Fin m → ZMod q => linearMapEval v z = y2)).card := by
  classical
  obtain ⟨j, hj⟩ := hv
  let t : Fin m → ZMod q := fun i => if i = j then (y2 - y1) * (v j)⁻¹ else 0
  have ht : linearMapEval v t = y2 - y1 := by
    unfold linearMapEval t
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [mul_left_comm, mul_inv_cancel₀ hj, mul_one]
  have hadd (x : Fin m → ZMod q) :
      linearMapEval v (x + t) = linearMapEval v x + linearMapEval v t := by
    simp [linearMapEval, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hsub (x : Fin m → ZMod q) :
      linearMapEval v (x - t) = linearMapEval v x - linearMapEval v t := by
    simp [linearMapEval, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  apply Finset.card_nbij' (fun x => x + t) (fun x => x - t)
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hadd, hx', ht]; ring⟩
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsub, hx', ht]; ring⟩
  · intro x _
    exact add_sub_cancel_right x t
  · intro x _
    exact sub_add_cancel x t
