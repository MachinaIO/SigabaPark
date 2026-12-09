import Definitions.Def_Foundations_RSAFDHBranch

open Foundations RSAFDHBranch RevealInversion

/-- In the random-function hybrid of ROM RSA-FDH, exactly half of accepted fresh forgeries use the hidden branch. This factor of two holds for every fixed root table and bounded adaptive signing strategy, independently of the signing and hash query counts. -/
theorem solution {I X Y : Type} [Fintype I] [DecidableEq I] [DecidableEq Y]
    (f : X → Y) (A : Strategy I (Bool × X) (Bool → Y)) (roots : I → Bool → X) (t : ℕ) :
    (∑ j : I, ∑ bits : I → Bool, if (branch f A roots t bits j).isSome then (1 : ℕ) else 0) =
      2 * ∑ j : I, ∑ bits : I → Bool,
        if branch f A roots t bits j = some (!(bits j)) then (1 : ℕ) else 0 := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let B := fun bits => branch f A roots t bits j
  let point := fun (bits : I → Bool) => if B bits = some (!(bits j)) then (1 : ℕ) else 0
  have sumEq := (flip j).sum_comp point
  have opposite (bits : I → Bool) : point (flip j bits) =
      if B bits = some (bits j) then 1 else 0 := by
    simp only [point,B,flipBranch]
    simp [RSAFDHBranch.flip]
  have split (bits : I → Bool) : (if (B bits).isSome then (1 : ℕ) else 0) =
      point bits + point (flip j bits) := by
    rw [opposite]
    cases eq : B bits with
    | none => simp [point,eq]
    | some b => cases h : bits j <;> cases b <;> simp [point,eq,h]
  change (∑ bits, if (B bits).isSome then (1 : ℕ) else 0) = 2 * ∑ bits, point bits
  simp_rw [split]
  rw [Finset.sum_add_distrib,sumEq,two_mul]
