import Definitions.Def_WE_RefutationHybrid

open AdvancedEncryption.WE.RefutationHybrid

theorem solution (T : ℕ)
    (p : Fin (T + 1) → ℝ) (ε : ℝ)
    (hstep : ∀ i : Fin T, |p i.castSucc - p i.succ| ≤ ε) :
    |p ⟨0, Nat.zero_lt_succ T⟩ - p ⟨T, Nat.lt_succ_self T⟩| ≤ (T : ℝ) * ε := by
  induction T with
  | zero =>
    simp
  | succ T ih =>
    let q : Fin (T + 1) → ℝ := fun j => p j.castSucc
    have hq : ∀ i : Fin T, |q i.castSucc - q i.succ| ≤ ε := by
      intro i
      have h1 : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
      simpa [q, h1] using hstep i.castSucc
    have hprev : |p ⟨0, Nat.zero_lt_succ (T + 1)⟩ -
        p ⟨T, Nat.lt_succ_of_lt (Nat.lt_succ_self T)⟩| ≤ (T : ℝ) * ε := by
      simpa [q] using ih q hq
    have hlast : |p ⟨T, Nat.lt_succ_of_lt (Nat.lt_succ_self T)⟩ -
        p ⟨T + 1, Nat.lt_succ_self (T + 1)⟩| ≤ ε := by
      simpa using hstep ⟨T, Nat.lt_succ_self T⟩
    have htri : |p ⟨0, Nat.zero_lt_succ (T + 1)⟩ - p ⟨T + 1, Nat.lt_succ_self (T + 1)⟩| ≤
        |p ⟨0, Nat.zero_lt_succ (T + 1)⟩ - p ⟨T, Nat.lt_succ_of_lt (Nat.lt_succ_self T)⟩| +
        |p ⟨T, Nat.lt_succ_of_lt (Nat.lt_succ_self T)⟩ - p ⟨T + 1, Nat.lt_succ_self (T + 1)⟩| :=
      abs_sub_le _ _ _
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith
