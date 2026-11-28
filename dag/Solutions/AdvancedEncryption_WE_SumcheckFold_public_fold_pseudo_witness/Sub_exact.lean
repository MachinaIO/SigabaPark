import Definitions.Def_WE_SumcheckFold

open AdvancedEncryption.WE.CircuitSAT AdvancedEncryption.WE.SumcheckFold

private lemma effWire_zero_val {n s : ℕ} (j : Fin s) :
    (effWire j (0 : Fin (n + 1 + s))).val = 0 := by
  unfold effWire
  split_ifs <;> rfl

theorem solution
    {F : Type*} [Field F] {n s : ℕ} (hs : 2 ≤ s) (r : F) :
    ∃ w : Fin (n + 1 + s) → F,
      foldedEval (modConstraints (allNand00 n s) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hs) F w) r = 0 ∧
      ∃ k : Fin (1 + n + s + 1),
        modConstraints (allNand00 n s) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hs) F w k ≠ 0 := by
  by_cases hr : 1 + r = 0
  · let w : Fin (n + 1 + s) → F := fun i =>
      if i.val = 0 then 1
      else if i.val = n + s - 1 then 1
      else if i.val = n + s then 1
      else 0
    have hw_eq0 : ∀ i : Fin (n + 1 + s), i.val = 0 → w i = 1 := fun i hi => by
      dsimp only [w]; rw [if_pos hi]
    have hw_eq1 : ∀ i : Fin (n + 1 + s), i.val = n + s - 1 → w i = 1 := fun i hi => by
      dsimp only [w]; rw [if_neg (by omega), if_pos hi]
    have hw_eq2 : ∀ i : Fin (n + 1 + s), i.val = n + s → w i = 1 := fun i hi => by
      dsimp only [w]; rw [if_neg (by omega), if_neg (by omega), if_pos hi]
    have hw_other : ∀ i : Fin (n + 1 + s),
        i.val ≠ 0 → i.val ≠ n + s - 1 → i.val ≠ n + s → w i = 0 := fun i h0 h1 h2 => by
      dsimp only [w]; rw [if_neg h0, if_neg h1, if_neg h2]
    refine ⟨w, ?_, ?_⟩
    · let c := modConstraints (allNand00 n s) (by omega) F w
      let k₁ : Fin (1 + n + s + 1) := ⟨n + s - 1, by omega⟩
      let k₂ : Fin (1 + n + s + 1) := ⟨n + s, by omega⟩
      have hne12 : k₁ ≠ k₂ := by
        intro h; have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega
      have hzero : ∀ k : Fin (1 + n + s + 1), k ∉ ({k₁, k₂} : Finset (Fin (1 + n + s + 1))) →
          c k * r ^ k.val = 0 := by
        intro k hk
        have hklt := k.isLt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hnk1 : k.val ≠ n + s - 1 := fun h => hk.1 (Fin.ext h)
        have hnk2 : k.val ≠ n + s := fun h => hk.2 (Fin.ext h)
        have hck : c k = 0 := by
          dsimp only [c, modConstraints]
          split_ifs with h0 h1 h2
          · rw [hw_eq0 _ rfl]; ring
          · rw [hw_other _ h0 (by omega) (by omega)]; ring
          · simp only [allNand00]
            rw [hw_eq0 _ (effWire_zero_val _),
                hw_other _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
            ring
          · rw [hw_eq2 _ rfl]; ring
        simp [hck]
      have hk1 : c k₁ = 1 := by
        dsimp only [c, modConstraints, k₁]
        split_ifs with h0 h1 h2
        · omega
        · omega
        · simp only [allNand00]
          rw [hw_eq0 _ (effWire_zero_val _), hw_eq1 _ (by dsimp; omega)]
          ring
        · omega
      have hk2 : c k₂ = 1 := by
        dsimp only [c, modConstraints, k₂]
        split_ifs with h0 h1 h2
        · omega
        · omega
        · simp only [allNand00]
          rw [hw_eq0 _ (effWire_zero_val _), hw_eq2 _ (by dsimp; omega)]
          ring
        · omega
      unfold foldedEval
      change ∑ k : Fin (1 + n + s + 1), c k * r ^ k.val = 0
      rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₂} : Finset _)) (fun k _ hk => hzero k hk)]
      rw [Finset.sum_pair hne12, hk1, hk2]
      dsimp only [k₁, k₂]
      have hpow : r ^ (n + s) = r ^ (n + s - 1) * r := by
        have hns : n + s = (n + s - 1) + 1 := by omega
        conv_lhs => rw [hns, pow_succ]
      rw [hpow]
      calc (1 : F) * r ^ (n + s - 1) + 1 * (r ^ (n + s - 1) * r)
          = r ^ (n + s - 1) * (1 + r) := by ring
        _ = r ^ (n + s - 1) * 0 := by rw [hr]
        _ = 0 := mul_zero _
    · refine ⟨⟨n + s, by omega⟩, ?_⟩
      dsimp only [modConstraints]
      split_ifs with h0 h1 h2
      · omega
      · omega
      · simp only [allNand00]
        rw [hw_eq0 _ (effWire_zero_val _), hw_eq2 _ (by dsimp; omega)]
        have h1 : (1 : F) + 1 * 1 - 1 = 1 := by ring
        rw [h1]
        exact one_ne_zero
      · omega
  · let t : F := r * (1 + r)⁻¹
    let w : Fin (n + 1 + s) → F := fun i =>
      if i.val = 0 then 1
      else if i.val = n + s then t
      else 0
    have hw_eq0 : ∀ i : Fin (n + 1 + s), i.val = 0 → w i = 1 := fun i hi => by
      dsimp only [w]; rw [if_pos hi]
    have hw_eqt : ∀ i : Fin (n + 1 + s), i.val = n + s → w i = t := fun i hi => by
      dsimp only [w]; rw [if_neg (by omega), if_pos hi]
    have hw_other : ∀ i : Fin (n + 1 + s),
        i.val ≠ 0 → i.val ≠ n + s → w i = 0 := fun i h0 h1 => by
      dsimp only [w]; rw [if_neg h0, if_neg h1]
    refine ⟨w, ?_, ?_⟩
    · let c := modConstraints (allNand00 n s) (by omega) F w
      let k₁ : Fin (1 + n + s + 1) := ⟨n + s, by omega⟩
      let k₂ : Fin (1 + n + s + 1) := ⟨1 + n + s, by omega⟩
      have hne12 : k₁ ≠ k₂ := by
        intro h; have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega
      have hzero : ∀ k : Fin (1 + n + s + 1), k ∉ ({k₁, k₂} : Finset (Fin (1 + n + s + 1))) →
          c k * r ^ k.val = 0 := by
        intro k hk
        have hklt := k.isLt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hnk1 : k.val ≠ n + s := fun h => hk.1 (Fin.ext h)
        have hnk2 : k.val ≠ 1 + n + s := fun h => hk.2 (Fin.ext h)
        have hck : c k = 0 := by
          dsimp only [c, modConstraints]
          split_ifs with h0 h1 h2
          · rw [hw_eq0 _ rfl]; ring
          · rw [hw_other _ h0 (by omega)]; ring
          · simp only [allNand00]
            rw [hw_eq0 _ (effWire_zero_val _),
                hw_other _ (by dsimp; omega) (by dsimp; omega)]
            ring
          · omega
        simp [hck]
      have hk1 : c k₁ = t := by
        dsimp only [c, modConstraints, k₁]
        split_ifs with h0 h1 h2
        · omega
        · omega
        · simp only [allNand00]
          rw [hw_eq0 _ (effWire_zero_val _), hw_eqt _ (by dsimp; omega)]
          ring
        · omega
      have hk2 : c k₂ = t - 1 := by
        dsimp only [c, modConstraints, k₂]
        split_ifs with h0 h1 h2
        · omega
        · omega
        · omega
        · rw [hw_eqt _ rfl]
      unfold foldedEval
      change ∑ k : Fin (1 + n + s + 1), c k * r ^ k.val = 0
      rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₂} : Finset _)) (fun k _ hk => hzero k hk)]
      rw [Finset.sum_pair hne12, hk1, hk2]
      dsimp only [k₁, k₂]
      have hpow : r ^ (1 + n + s) = r ^ (n + s) * r := by
        have hns : 1 + n + s = (n + s) + 1 := by omega
        conv_lhs => rw [hns, pow_succ]
      rw [hpow]
      have ht : t * (1 + r) = r := by
        dsimp [t]
        rw [mul_assoc, inv_mul_cancel₀ hr, mul_one]
      calc t * r ^ (n + s) + (t - 1) * (r ^ (n + s) * r)
          = r ^ (n + s) * (t * (1 + r) - r) := by ring
        _ = r ^ (n + s) * (r - r) := by rw [ht]
        _ = 0 := by ring
    · refine ⟨⟨1 + n + s, by omega⟩, ?_⟩
      dsimp only [modConstraints]
      split_ifs with h0 h1 h2
      · omega
      · omega
      · omega
      · rw [hw_eqt _ rfl]
        intro hsub
        have ht1 : t = 1 := sub_eq_zero.mp hsub
        have htr : t * (1 + r) = r := by
          dsimp [t]
          rw [mul_assoc, inv_mul_cancel₀ hr, mul_one]
        rw [ht1, one_mul] at htr
        have h10 : (1 : F) = 0 := by
          have := congrArg (fun x : F => x - r) htr
          simpa using this
        exact one_ne_zero h10
