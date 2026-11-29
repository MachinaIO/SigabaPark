import Definitions.Def_BinaryKernelLift

open OpenProblems.HighSparkGapSVP_V2 OpenProblems.BinaryKernelLift

theorem solution {m n D w b : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (P : Prop) (hD : 2*w < D) (hb : ∀ i j, (B i j).natAbs ≤ b)
    (hyes : P → ∃ x, isNonzeroVec x ∧ B.mulVec x = 0 ∧ l1Norm x ≤ w)
    (hno : ¬P → ∀ v : Fin n → ZMod 2, v ≠ 0 →
      (B.map (Int.castRingHom (ZMod 2))).mulVec v = 0 → D ≤ hammingWeightModQ v) :
    ∃ C : Matrix (Fin (n+m)) (Fin n) ℤ, C = penalized D B ∧ 2*w < D ∧
      (∀ i j, (C i j).natAbs ≤ max 1 (D*b)) ∧
      (P → ∃ x, isNonzeroVec x ∧ l1Norm x ≤ w ∧ l1Norm (C.mulVec x) ≤ w) ∧
      (¬P → ∀ x, isNonzeroVec x → D ≤ l1Norm (C.mulVec x)) := by
  refine ⟨penalized D B, rfl, hD, height B hb, ?_, ?_⟩
  · intro hp
    obtain ⟨x,hx,hBx,hw⟩ := hyes hp
    exact ⟨x,hx,hw,by rw [norm_action,hBx]; simpa [l1Norm] using hw⟩
  · intro hp x hx
    rw [norm_action]
    by_cases h : B.mulVec x = 0
    · exact (integer_distance B (hno hp) x hx h).trans (Nat.le_add_right _ _)
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      have hi' : (B.mulVec x i) ≠ 0 := hi
      have hpos : 0 < l1Norm (B.mulVec x) :=
        lt_of_lt_of_le (Int.natAbs_pos.mpr hi') (Finset.single_le_sum
          (f:=fun j => (B.mulVec x j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      exact (Nat.le_mul_of_pos_right _ hpos).trans (Nat.le_add_left _ _)
