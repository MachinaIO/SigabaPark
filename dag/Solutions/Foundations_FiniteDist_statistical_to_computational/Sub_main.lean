import Definitions.Def_Foundations_FiniteDist

open Foundations SigabaNeo Cslib.Probability.PMF FiniteDist

theorem solution (b : ℕ) {α : Type} [Fintype α] (p q : PMF α)
    (encode : α → List Bool) (h : dist p q ≤ 1 / (2:ℝ)^b) (A : Machine) :
    IndistBits (b+b) A.cost (A.acceptProb (p.map encode)) (A.acceptProb (q.map encode)) := by
  have he := (machine_bound p q encode A).trans h
  have hb := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^b)).mp he
  have hs := mul_self_le_mul_self (mul_nonneg (abs_nonneg _) (by positivity)) hb
  rw [mul_one] at hs
  unfold IndistBits
  rw [pow_add]
  calc
    _ = (|(A.acceptProb (p.map encode) - A.acceptProb (q.map encode))| * 2^b)^2 := by
      rw [mul_pow,sq_abs]; ring
    _ ≤ 1 := by simpa [pow_two] using hs
    _ ≤ _ := by exact_mod_cast A.one_le_cost
