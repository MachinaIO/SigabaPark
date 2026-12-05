import Definitions.Def_Foundations_Impl_MerkleTree
import Theorems.Thm_Foundations_MerkleTree_extract_spec

open SigabaNeo Foundations Foundations.MerkleTree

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


/-- An accepting proof decodes to siblings of `t` bits that climb to the digest. -/
private theorem of_verifyB (q : MerkleTree.Params) (g : List Bool → List Bool)
    (iw x y π : List Bool) (h : verifyB q g iw x y π = true) :
    ∃ ss, decodeArgs q.depth π = some ss ∧ IsPosW q iw ∧ y.length = q.digestLen ∧
      (∀ s ∈ ss, s.length = q.digestLen) ∧ climb g (iw.length - 1) 0 (g x) ss = y := by
  unfold verifyB at h
  split at h
  · next ss hd =>
    simp only [decide_eq_true_eq] at h
    exact ⟨ss, hd, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · simp at h

theorem solution (q : MerkleTree.Params)
    (k secBits F c : ℕ) (implh : Impl CRHash.sig) (implADS : Impl ADS.sig)
    (f : List Bool → List Bool → List Bool)
    (hmt : MerkleTree.IsMT q k secBits implh implADS f)
    (hwd : CRHash.WellDefined (MerkleTree.hParams q k) implh)
    (hcr : CRHash.CollisionResistant (MerkleTree.hParams q k) implh)
    (hred : ∀ A : Machine, ∃ B : Machine,
      MerkleTree.IsReduction q k secBits implh f A B ∧ B.cost ≤ F * A.cost + c)
    (hbits : 2 ^ secBits * (F + c) ≤ 2 ^ k) :
    ADS.Correct (MerkleTree.adsParams q secBits) implADS ∧
      ADS.Secure (MerkleTree.adsParams q secBits) implADS := by
  obtain ⟨hc, hset, hhp, hver⟩ := hmt
  -- `f Λ` maps items and pairs of digests to digests
  have hfl : ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support, ∀ x : List Bool,
      (x.length = q.itemLen ∨ x.length = 2 * q.digestLen) → (f Λ x).length = q.digestLen := by
    intro Λ hΛ x hx
    have h := hwd Λ x hΛ (by
      simp only [CRHash.IsMsg, HasLen, hParams, Finset.mem_insert, Finset.mem_singleton]
      exact hx)
    rw [hc Λ hΛ x hx, prob_pure_len] at h
    by_contra hne
    rw [ite_eq_right (by simpa [hParams] using hne)] at h
    norm_num at h
  refine ⟨?_, ?_⟩
  · -- correctness
    intro Λ T hΛ hT
    rw [hset] at hΛ
    obtain ⟨hTl, hTx⟩ := hT
    have hTl' : T.length = 2 ^ q.depth := by simpa [adsParams] using hTl
    have hTx' : ∀ x ∈ T, x.length = q.itemLen := fun x hx => by
      simpa [ADS.IsItem, adsParams] using hTx x hx
    obtain ⟨hh, hp⟩ := hhp Λ hΛ T ⟨hTl, hTx⟩
    have hroot := length_root (f Λ) q.itemLen q.digestLen (hfl Λ hΛ) q.depth T hTl' hTx'
    refine ⟨?_, ?_⟩
    · rw [hh, prob_pure_len, ite_eq_left (by simpa [adsParams] using hroot)]
    · intro i hi1 hi2
      have hi2' : i ≤ 2 ^ q.depth := by simpa [adsParams] using hi2
      simp only [ADS.honestLaw]
      rw [hh, PMF.pure_bind, hp i hi1 hi2', PMF.pure_bind, hver Λ hΛ,
        verifyB_honest q (f Λ) (hfl Λ hΛ) T hTl' hTx' i hi1 hi2']
      simp
  · -- security
    intro A
    obtain ⟨B, hB, hcost⟩ := hred A
    have hcrB := hcr B
    unfold WinBits at hcrB ⊢
    have hp : prob (ADS.adsExp (adsParams q secBits) implADS A) (fun w => w = true) ≤
        prob (CRHash.crExp (hParams q k) implh B) (fun w => w = true) := by
      unfold ADS.adsExp CRHash.crExp
      rw [hset]
      apply prob_bind_le
      intro Λ hΛ
      rw [hB Λ hΛ, PMF.bind_map]
      apply prob_bind_le
      intro out _
      simp only [Function.comp_apply]
      by_cases hwin : ∃ y iw x π x' π' : List Bool,
          decodeArgs 6 out = some [y, iw, x, π, x', π'] ∧
          x.length = q.itemLen ∧ x'.length = q.itemLen ∧ x ≠ x' ∧
          verifyB q (f Λ) iw x y π = true ∧ verifyB q (f Λ) iw x' y π' = true
      · obtain ⟨y, iw, x, π, x', π', hd, hx, hx', hne, hv, hv'⟩ := hwin
        obtain ⟨ss, hss, hpos, hy, hs, hcl⟩ := of_verifyB q (f Λ) iw x y π hv
        obtain ⟨ss', hss', -, -, hs', hcl'⟩ := of_verifyB q (f Λ) iw x' y π' hv'
        obtain ⟨u, v, hex, huv, hu, hv, hfuv⟩ :=
          MerkleTree.extract_spec q (f Λ) (hfl Λ hΛ) (iw.length - 1) x x' ss ss' hx hx' hne
            (by rw [(length_of_decodeArgs hss).1, (length_of_decodeArgs hss').1]) hs hs'
            (hcl.trans hcl'.symm)
        have hpost : post q (f Λ) out = encodeTuple [u, v] := by
          unfold post
          rw [hd]
          simp only
          rw [hss, hss']
          simp only
          rw [if_pos ⟨hy, hpos, hx, hx', hs, hs'⟩, hex]
        have hd2 := decodeArgs_encodeTuple [u, v]
        simp only [List.length_cons, List.length_nil] at hd2
        rw [hpost, hd2]
        simp only
        unfold CRHash.isCollision
        rw [ite_eq_left ⟨by simpa [CRHash.IsMsg, HasLen, hParams] using hu,
          by simpa [CRHash.IsMsg, HasLen, hParams] using hv, huv⟩, hc Λ hΛ u hu, hc Λ hΛ v hv,
          PMF.pure_bind, PMF.pure_map, hfuv,
          show decide (f Λ v = f Λ v) = true from decide_eq_true rfl, prob_pure_true,
          ite_eq_left rfl]
        exact prob_le_one' _ _
      · refine le_trans ?_ (prob_nonneg' _ _)
        split
        · rename_i y iw x π x' π' hd
          unfold ADS.isDoubleProof
          split_ifs with hcond
          · rw [hver Λ hΛ, hver Λ hΛ, PMF.pure_bind, PMF.pure_map, prob_pure_true]
            split_ifs with hb
            · simp only [Bool.and_eq_true] at hb
              exact absurd ⟨y, iw, x, π, x', π', hd, by simpa [ADS.IsItem, adsParams] using
                hcond.2.2.1, by simpa [ADS.IsItem, adsParams] using hcond.2.2.2.1,
                hcond.2.2.2.2, hb.1, hb.2⟩ hwin
            · exact le_rfl
          · rw [prob_pure_true]; simp
        · rw [prob_pure_true]; simp
    have hpA0 := prob_nonneg' (ADS.adsExp (adsParams q secBits) implADS A) (fun w => w = true)
    have hA1 : (1 : ℝ) ≤ A.cost := by exact_mod_cast A.one_le_cost
    have hb' : (2 : ℝ) ^ secBits * ((F : ℝ) + c) ≤ (2 : ℝ) ^ k := by exact_mod_cast hbits
    have hcost' : (B.cost : ℝ) ≤ (F : ℝ) * A.cost + c := by exact_mod_cast hcost
    have hFc : (0 : ℝ) < (F : ℝ) + c := by
      have : 0 < F + c := by
        rcases Nat.eq_zero_or_pos (F + c) with h | h
        · have hF : F = 0 := by omega
          have hc0 : c = 0 := by omega
          have := B.one_le_cost
          rw [hF, hc0] at hcost; simp at hcost; omega
        · exact h
      exact_mod_cast this
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg F
    have key : (2 : ℝ) ^ secBits *
        prob (ADS.adsExp (adsParams q secBits) implADS A) (fun w => w = true) * ((F : ℝ) + c) ≤
        (A.cost : ℝ) * ((F : ℝ) + c) := by
      calc (2 : ℝ) ^ secBits *
            prob (ADS.adsExp (adsParams q secBits) implADS A) (fun w => w = true) * ((F : ℝ) + c)
          = (2 : ℝ) ^ secBits * ((F : ℝ) + c) *
            prob (ADS.adsExp (adsParams q secBits) implADS A) (fun w => w = true) := by ring
        _ ≤ (2 : ℝ) ^ k *
            prob (ADS.adsExp (adsParams q secBits) implADS A) (fun w => w = true) :=
          mul_le_mul_of_nonneg_right hb' hpA0
        _ ≤ (2 : ℝ) ^ k * prob (CRHash.crExp (hParams q k) implh B) (fun w => w = true) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ (B.cost : ℝ) := by simpa [hParams] using hcrB
        _ ≤ (F : ℝ) * A.cost + c := hcost'
        _ ≤ (A.cost : ℝ) * ((F : ℝ) + c) := by nlinarith
    exact le_of_mul_le_mul_right key hFc
