import Definitions.Def_WE_L1Homogenize

open AdvancedEncryption.WE.L1Homogenize

theorem solution
    (m n : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ) (w D : ℕ)
    (z : Fin n → ℤ) (k : ℤ)
    (hsvp : ∀ z' : Fin n → ℤ, isNonzeroVec z' → D ≤ l1Norm (B.mulVec z'))
    (hcvp : ∀ z' : Fin n → ℤ, D ≤ l1Norm (fun i => (B.mulVec z') i - t i))
    (hw : D ≤ 2 * w)
    (hnz : isNonzeroVec z ∨ k ≠ 0) :
    D ≤ kannanEval B t w z k := by
  unfold kannanEval
  by_cases hk0 : k.natAbs = 0
  · have hk : k = 0 := Int.natAbs_eq_zero.mp hk0
    subst hk
    have hz : isNonzeroVec z := by
      rcases hnz with hz | hkne
      · exact hz
      · exact absurd rfl hkne
    have h0 := hsvp z hz
    simp only [zero_mul, sub_zero, Int.natAbs_zero, Nat.zero_mul, Nat.add_zero]
    exact h0
  · by_cases hk1 : k.natAbs = 1
    · rcases Int.natAbs_eq k with hpos | hneg
      · have hk : k = 1 := by simpa [hk1] using hpos
        subst hk
        have h1 := hcvp z
        simp only [one_mul, Int.natAbs_one]
        omega
      · have hk : k = -1 := by simpa [hk1] using hneg
        subst hk
        have h1 := hcvp (-z)
        have heq :
            l1Norm (fun i => (B.mulVec z) i - (-1 : ℤ) * t i) =
              l1Norm (fun i => (B.mulVec (-z)) i - t i) := by
          unfold l1Norm
          refine Finset.sum_congr rfl ?_
          intro i _
          have hneg_eq :
              (B.mulVec (-z)) i - t i = -((B.mulVec z) i - (-1 : ℤ) * t i) := by
            rw [Matrix.mulVec_neg, Pi.neg_apply]
            ring
          dsimp only
          rw [hneg_eq, Int.natAbs_neg]
        omega
    · have hk2 : 2 ≤ k.natAbs := by omega
      have hmul : 2 * w ≤ k.natAbs * w := Nat.mul_le_mul_right w hk2
      omega
