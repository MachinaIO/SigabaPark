import Definitions.Def_BinaryKernelLift

open OpenProblems.HighSparkGapSVP_V2 OpenProblems.BinaryKernelLift

theorem OpenProblems.BinaryKernelLift.signed_lift_rectangular_gap {m n D w b : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (P : Prop) (hD : 2*w < D) (hb : ∀ i j, (B i j).natAbs ≤ b)
    (hyes : P → ∃ x, isNonzeroVec x ∧ B.mulVec x = 0 ∧ l1Norm x ≤ w)
    (hno : ¬P → ∀ v : Fin n → ZMod 2, v ≠ 0 →
      (B.map (Int.castRingHom (ZMod 2))).mulVec v = 0 → D ≤ hammingWeightModQ v) :
    ∃ C : Matrix (Fin (n+m)) (Fin n) ℤ, C = penalized D B ∧ 2*w < D ∧
      (∀ i j, (C i j).natAbs ≤ max 1 (D*b)) ∧
      (P → ∃ x, isNonzeroVec x ∧ l1Norm x ≤ w ∧ l1Norm (C.mulVec x) ≤ w) ∧
      (¬P → ∀ x, isNonzeroVec x → D ≤ l1Norm (C.mulVec x)) := by sorry
