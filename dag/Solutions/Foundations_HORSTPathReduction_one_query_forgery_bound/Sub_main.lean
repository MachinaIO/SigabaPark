import Definitions.Def_Foundations_HORSTPathReduction

open Foundations Foundations.HORSTPathReduction Foundations.HORST Foundations.HORSTFrontierFinder

variable {M X Y : Type} {d : ℕ} [DecidableEq M] [DecidableEq Y] (P : M → Finset (Index d)) (f : X → Y) (h : Y × Y → Y)

theorem solution [LinearOrder (Index d)] [Fintype X] [Nonempty X] {R : Type} [Fintype R] [Nonempty R]
    (drivers : R → Adversary P X Y) (ell : ℕ) (hw : ∀ m,(P m).card=ell) (inj : Function.Injective P)
    :
    let N := Fintype.card (Index d)
    let den : ℚ := Fintype.card R * Fintype.card (Index d → X)
    let forg := ∑ r,∑ sk : Index d → X,HORSTPathReduction.bit (HORSTPathReduction.accept P f h (drivers r) sk)
    let col := ∑ r,∑ sk : Index d → X,HORSTPathReduction.bit (wins h (collider P f h (drivers r) sk))
    let inv := ∑ r,∑ j : Index d,∑ z : X × (Index d → X),
      if RevealInversion.wins f (f z.1) (inverter P f (base P h (drivers r)) (f z.1) z.2 j) then (1 : ℕ) else 0
    (forg : ℚ)/den ≤ (col : ℚ)/den + N*((inv : ℚ)/(Fintype.card R*N*Fintype.card X*Fintype.card (Index d → X))) := by
  exact Foundations.HORSTPathReduction.advantage P f h drivers ell hw inj
