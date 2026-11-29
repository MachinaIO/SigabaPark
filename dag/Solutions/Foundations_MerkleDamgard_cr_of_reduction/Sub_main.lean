import Definitions.Def_Foundations_Impl_MerkleDamgard
import Theorems.Thm_Foundations_MerkleDamgard_extract_spec

open SigabaNeo Foundations Foundations.MerkleDamgard

/-! ### Probabilities -/

private theorem outer_le_one {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 :=
  (p.toOuterMeasure_mono (t := Set.univ) (Set.subset_univ _)).trans
    (le_of_eq ((p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)))

private theorem prob_nonneg' {α : Type} (p : PMF α) (E : α → Prop) : 0 ≤ prob p E :=
  ENNReal.toReal_nonneg

private theorem prob_le_one' {α : Type} (p : PMF α) (E : α → Prop) : prob p E ≤ 1 := by
  unfold prob
  have h := outer_le_one p {a | E a}
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h)
    ENNReal.one_ne_top).2 h |>.trans_eq ENNReal.toReal_one

private theorem prob_pure_true (b : Bool) :
    prob (PMF.pure b) (fun w => w = true) = if b = true then 1 else 0 := by
  unfold prob
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases hb : b = true <;> simp [hb]

private theorem prob_pure_len (a : List Bool) (n : ℕ) :
    prob (PMF.pure a) (fun h => h.length = n) = if a.length = n then 1 else 0 := by
  unfold prob
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases ha : a.length = n <;> simp [ha]

private theorem prob_bind_le {α β : Type} (μ : PMF α) (k₁ k₂ : α → PMF β) (E : β → Prop)
    (h : ∀ a ∈ μ.support, prob (k₁ a) E ≤ prob (k₂ a) E) :
    prob (μ.bind k₁) E ≤ prob (μ.bind k₂) E := by
  unfold prob at h ⊢
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _))
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  apply tsum_le_tsum
  intro a
  simp only
  by_cases ha : a ∈ μ.support
  · exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _))).1 (h a ha)) (zero_le)
  · rw [PMF.apply_eq_zero_iff μ a |>.2 ha]
    simp

private theorem decodeArgs_two (x y : List Bool) :
    decodeArgs 2 (encodeTuple [x, y]) = some [x, y] := by
  have h : ∃ xs : List (List Bool), xs.length = 2 ∧ encodeTuple xs = encodeTuple [x, y] :=
    ⟨[x, y], rfl, rfl⟩
  unfold decodeArgs
  rw [dite_eq_left h]
  exact congrArg some (encodeTuple_injective (Classical.choose_spec h).2)

theorem solution (q : MerkleDamgard.Params) (hq : q.Valid)
    (k secBits F c : ℕ) (implh implMD : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool)
    (hmd : MerkleDamgard.IsMD q k secBits implh implMD f)
    (hwd : CRHash.WellDefined (MerkleDamgard.hParams q k) implh)
    (hcr : CRHash.CollisionResistant (MerkleDamgard.hParams q k) implh)
    (hred : ∀ A : Machine, ∃ B : Machine,
      MerkleDamgard.IsReduction q k secBits implh f A B ∧ B.cost ≤ F * A.cost + c)
    (hbits : 2 ^ secBits * (F + c) ≤ 2 ^ k) :
    CRHash.WellDefined (MerkleDamgard.mdParams q secBits) implMD ∧
      CRHash.CollisionResistant (MerkleDamgard.mdParams q secBits) implMD := by
  obtain ⟨hc, hset, hmdh⟩ := hmd
  -- the compression function maps `(n+ℓ)`-bit words to `n`-bit words
  have hfl : ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support, ∀ x : List Bool,
      x.length = q.chainLen + q.blockLen → (f Λ x).length = q.chainLen := by
    intro Λ hΛ x hx
    have h := hwd Λ x hΛ (by simp [CRHash.IsMsg, HasLen, hParams, hx])
    rw [hc Λ hΛ x hx, prob_pure_len] at h
    by_contra hne
    rw [ite_eq_right (by simpa [hParams] using hne)] at h
    norm_num at h
  have hmsg : ∀ m : List Bool, CRHash.IsMsg (mdParams q secBits) m ↔ m.length ≤ q.maxLen := by
    intro m
    simp only [CRHash.IsMsg, HasLen, mdParams, Finset.mem_range]
    omega
  refine ⟨?_, ?_⟩
  · -- well-definedness
    intro Λ M hΛ hM
    rw [hset] at hΛ
    rw [hmdh Λ hΛ M ((hmsg M).1 hM), prob_pure_len,
      ite_eq_left (by simpa [mdParams] using length_mdHash q hq (f Λ) (hfl Λ hΛ) M)]
  · -- collision resistance
    intro A
    obtain ⟨B, hB, hcost⟩ := hred A
    have hcrB := hcr B
    unfold WinBits at hcrB ⊢
    have hp : prob (CRHash.crExp (mdParams q secBits) implMD A) (fun w => w = true) ≤
        prob (CRHash.crExp (hParams q k) implh B) (fun w => w = true) := by
      unfold CRHash.crExp
      rw [hset]
      apply prob_bind_le
      intro Λ hΛ
      rw [hB Λ hΛ, PMF.bind_map]
      apply prob_bind_le
      intro out _
      simp only [Function.comp_apply]
      by_cases hwin : ∃ M M' : List Bool, decodeArgs 2 out = some [M, M'] ∧
          M.length ≤ q.maxLen ∧ M'.length ≤ q.maxLen ∧ M ≠ M' ∧
          mdHash q (f Λ) M = mdHash q (f Λ) M'
      · obtain ⟨M, M', hd, hM, hM', hne, hcol⟩ := hwin
        obtain ⟨x, y, hex, hxy, hx, hy, hfxy⟩ :=
          MerkleDamgard.extract_spec q hq (f Λ) (hfl Λ hΛ) M M' hM hM' hne hcol
        have hpost : post q (f Λ) out = encodeTuple [x, y] := by
          unfold post
          rw [hd]
          simp only
          rw [ite_eq_left ⟨hM, hM'⟩, hex]
        rw [hpost, decodeArgs_two]
        simp only
        unfold CRHash.isCollision
        rw [ite_eq_left ⟨by simp [CRHash.IsMsg, HasLen, hParams, hx],
          by simp [CRHash.IsMsg, HasLen, hParams, hy], hxy⟩, hc Λ hΛ x hx, hc Λ hΛ y hy,
          PMF.pure_bind, PMF.pure_map, hfxy,
          show decide (f Λ y = f Λ y) = true from decide_eq_true rfl, prob_pure_true, ite_eq_left rfl]
        exact prob_le_one' _ _
      · refine le_trans ?_ (prob_nonneg' _ _)
        split
        · rename_i m₀ m₁ hd
          unfold CRHash.isCollision
          split_ifs with hcond
          · rw [hmdh Λ hΛ m₀ ((hmsg m₀).1 hcond.1), hmdh Λ hΛ m₁ ((hmsg m₁).1 hcond.2.1),
              PMF.pure_bind, PMF.pure_map, prob_pure_true]
            split_ifs with hdec
            · exact absurd ⟨m₀, m₁, hd, (hmsg m₀).1 hcond.1, (hmsg m₁).1 hcond.2.1,
                hcond.2.2, of_decide_eq_true hdec⟩ hwin
            · exact le_rfl
          · rw [prob_pure_true]; simp
        · rw [prob_pure_true]; simp
    have hpA0 := prob_nonneg' (CRHash.crExp (mdParams q secBits) implMD A) (fun w => w = true)
    have hA1 : (1 : ℝ) ≤ A.cost := by exact_mod_cast A.one_le_cost
    have hB1 := B.one_le_cost
    have hb' : (2 : ℝ) ^ secBits * ((F : ℝ) + c) ≤ (2 : ℝ) ^ k := by exact_mod_cast hbits
    have hcost' : (B.cost : ℝ) ≤ (F : ℝ) * A.cost + c := by exact_mod_cast hcost
    have hFc : (0 : ℝ) < (F : ℝ) + c := by
      have : 0 < F + c := by
        rcases Nat.eq_zero_or_pos (F + c) with h | h
        · have hF : F = 0 := by omega
          have hc0 : c = 0 := by omega
          rw [hF, hc0] at hcost; simp at hcost; omega
        · exact h
      exact_mod_cast this
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg F
    have key : (2 : ℝ) ^ secBits *
        prob (CRHash.crExp (mdParams q secBits) implMD A) (fun w => w = true) * ((F : ℝ) + c) ≤
        (A.cost : ℝ) * ((F : ℝ) + c) := by
      calc (2 : ℝ) ^ secBits *
            prob (CRHash.crExp (mdParams q secBits) implMD A) (fun w => w = true) * ((F : ℝ) + c)
          = (2 : ℝ) ^ secBits * ((F : ℝ) + c) *
            prob (CRHash.crExp (mdParams q secBits) implMD A) (fun w => w = true) := by ring
        _ ≤ (2 : ℝ) ^ k *
            prob (CRHash.crExp (mdParams q secBits) implMD A) (fun w => w = true) :=
          mul_le_mul_of_nonneg_right hb' hpA0
        _ ≤ (2 : ℝ) ^ k * prob (CRHash.crExp (hParams q k) implh B) (fun w => w = true) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ (B.cost : ℝ) := by simpa [hParams] using hcrB
        _ ≤ (F : ℝ) * A.cost + c := hcost'
        _ ≤ (A.cost : ℝ) * ((F : ℝ) + c) := by nlinarith
    exact le_of_mul_le_mul_right key hFc
