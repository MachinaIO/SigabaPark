import Mathlib

/-!
# Algebraic Escape Hatches from Jacobian Left-Kernel Collapse (PR #325)

Formalizes the core algebraic structures needed to audit and refute three proposed
escape hatches from the Jacobian Left-Kernel Collapse of bilinear Witness Encryption:
1. Characteristic-`p` Frobenius `p`-th power zero-tests (`IsReduced` eliminates nilpotent wrappers).
2. Non-commutative group-ring two-sided compression (`twoSidedAction` over `MonoidAlgebra K G`,
   including modular group rings where `q ∣ |G|` and Maschke's theorem fails).
3. Overdetermined bilinear varieties (`vanishesOnImage` ideal membership distinguishers).
-/

namespace AdvancedEncryption.WE.JacobianEscapes

/-- Parameter bundle for bilinear compression escape-hatch analysis. -/
structure Params where
  /-- Field order `q`. -/
  q : ℕ
  /-- Matrix dimension `d`. -/
  d : ℕ
  /-- Number of public matrices / ring elements `L`. -/
  L : ℕ
  /-- Characteristic `p` of the base field. -/
  p : ℕ

/-- Two-sided multiplicative action `m ↦ a * m * b` in any multiplicative magma/ring. -/
def twoSidedAction {R : Type*} [Mul R] (a b m : R) : R :=
  a * m * b

/-- A function `P : β → K` vanishes identically on the image of `Φ : α → β`. -/
def vanishesOnImage {α β K : Type*} [Zero K] (Φ : α → β) (P : β → K) : Prop :=
  ∀ r : α, P (Φ r) = 0

end AdvancedEncryption.WE.JacobianEscapes
