import Definitions.Def_PathFilter

open PathFilter

private def emptyEquiv : Kernel [] ≃ Bool where
  toFun v := v.val.1
  invFun b := ⟨(b, ()), rfl⟩
  left_inv := by intro v; rfl
  right_inv := by intro b; rfl

private def zeroEquiv (es : List Bool) : Kernel (false :: es) ≃ Bool × Kernel es where
  toFun v := (v.val.1, ⟨v.val.2, by simpa [radical] using v.property.2⟩)
  invFun v := ⟨(v.1, v.2.val), by simpa [radical] using v.2.property⟩
  left_inv := by intro v; rfl
  right_inv := by intro v; rfl

private def singleEquiv : Kernel [true] ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨(false, false, ()), by simp [radical]⟩
  left_inv := by
    rintro ⟨⟨x, y, u⟩, h⟩
    simp [radical] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  right_inv := by intro u; rfl

private def pivotEquiv (b : Bool) (es : List Bool) :
    Kernel (true :: b :: es) ≃ Kernel es where
  toFun v := ⟨v.val.2.2, by
    have hy : v.val.2.1 = false := by simpa using v.property.1
    simpa [hy] using v.property.2.2⟩
  invFun v := ⟨(b && v.val.1, false, v.val), by simpa [radical] using v.property⟩
  left_inv := by
    intro v
    apply Subtype.ext
    have hy : v.val.2.1 = false := by simpa using v.property.1
    have hx : (b && v.val.2.2.1) = v.val.1 := by simpa using v.property.2.1
    exact Prod.ext hx (Prod.ext hy.symm rfl)
  right_inv := by intro v; rfl

theorem solution (es : List Bool) :
    Nat.card (PathFilter.Kernel es) * PathFilter.weight es ^ 2 = 2 ^ (es.length + 1) := by
  induction es using weight.induct with
  | case1 => simp [Nat.card_congr emptyEquiv, weight]
  | case2 es ih =>
    rw [Nat.card_congr (zeroEquiv es), Nat.card_prod]
    simp only [Nat.card_eq_fintype_card, Fintype.card_bool, weight, List.length_cons]
    rw [mul_assoc, ih, pow_succ]
    omega
  | case3 => simp [Nat.card_congr singleEquiv, weight]
  | case4 b es ih =>
    rw [Nat.card_congr (pivotEquiv b es)]
    simp only [weight, List.length_cons, mul_pow]
    calc
      _ = (Nat.card (Kernel es) * weight es ^ 2) * 4 := by rw [show (2 : Nat) ^ 2 = 4 by decide]; ac_rfl
      _ = _ := by rw [ih]; simp [pow_succ, Nat.mul_assoc]
