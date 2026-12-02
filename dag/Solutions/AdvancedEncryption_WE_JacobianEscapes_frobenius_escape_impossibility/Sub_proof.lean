import Definitions.Def_WE_JacobianEscapes

theorem solution
    {K : Type*} [CommRing K] [IsReduced K] (p : ℕ) (hp : 0 < p) (x : K) :
    x ^ p = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact IsReduced.eq_zero x ⟨p, h⟩
  · intro h
    rw [h]
    exact zero_pow (Nat.ne_of_gt hp)
