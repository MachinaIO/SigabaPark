import Definitions.Def_WE_MinRankLWE_NormalForm

open AdvancedEncryption.WE.MinRankLWE.NormalForm

theorem solution :
    (∀ (q B n : ℕ) [NeZero q], 2 * B + 1 ≤ q →
      (Finset.univ.filter (fun y : Fin n → ZMod q => ∀ l, isSmallMod q B (y l))).card ≤
        smallBoxCard q B n) ∧
    smallBoxCard (2 ^ 60) (2 ^ 27 - 1) 4 * 2 ^ 128 ≤ (2 ^ 60) ^ 4 := by
  constructor
  · intro q B n _ _
    let s1 : Finset (ZMod q) := Finset.univ.filter (fun x : ZMod q => isSmallMod q B x)
    have hset :
        Finset.univ.filter (fun y : Fin n → ZMod q => ∀ l, isSmallMod q B (y l)) =
          Fintype.piFinset (fun _ : Fin n => s1) := by
      ext y
      simp [s1, Fintype.mem_piFinset]
    rw [hset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    unfold smallBoxCard
    refine Nat.pow_le_pow_left ?_ n
    have hval_inj : Function.Injective (ZMod.val : ZMod q → ℕ) := by
      intro a b h
      have hcast := congrArg (Nat.cast (R := ZMod q)) h
      simpa [ZMod.natCast_zmod_val] using hcast
    have hsub : s1.image ZMod.val ⊆ Finset.range (B + 1) ∪ Finset.Ico (q - B) q := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      have hx' : isSmallMod q B x := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      rcases hx' with hle | hge
      · left; omega
      · right; exact ⟨hge, ZMod.val_lt x⟩
    calc
      s1.card = (s1.image ZMod.val).card := (Finset.card_image_of_injective s1 hval_inj).symm
      _ ≤ (Finset.range (B + 1) ∪ Finset.Ico (q - B) q).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (B + 1)).card + (Finset.Ico (q - B) q).card := Finset.card_union_le _ _
      _ = (B + 1) + (q - (q - B)) := by rw [Finset.card_range, Nat.card_Ico]
      _ ≤ 2 * B + 1 := by omega
  · unfold smallBoxCard
    norm_num
