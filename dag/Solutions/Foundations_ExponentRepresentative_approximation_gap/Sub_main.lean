import Definitions.Def_Foundations_RSA

open Foundations

theorem solution (t : ℕ) :
    let e := 26459 + 7216*t
    let k := 11 + 3*t
    (83, 89) ∈ RSA.primePairs 7 e ∧
    (3*3)^4 < 83*89 ∧
    e*3 = k*((83-1)*(89-1)) + 1 ∧
    1/(2*(3:ℚ)^2) < (k:ℚ)/3 - (e:ℚ)/(83*89) := by
  dsimp only
  refine ⟨?_, by decide, by ring, ?_⟩
  · simp only [RSA.primePairs, RSA.goodPrimes, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Ico]
    have h82 : Nat.Coprime (26459+7216*t) 82 := by
      rw [show 7216*t = 82*(88*t) by ring, Nat.coprime_add_mul_left_left]
      decide
    have h88 : Nat.Coprime (26459+7216*t) 88 := by
      rw [show 7216*t = 88*(82*t) by ring, Nat.coprime_add_mul_left_left]
      decide
    exact ⟨⟨⟨⟨by decide, by decide⟩, by decide, h82⟩,
      ⟨⟨by decide, by decide⟩, by decide, h88⟩⟩, by decide⟩
  · push_cast
    linarith [Nat.cast_nonneg (α := ℚ) t]
