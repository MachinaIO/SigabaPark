import Definitions.Def_Foundations_Impl_MerkleDamgard

/-! # Merkle–Damgård collision extraction and security transfer
Concrete proofs of the existing extraction and reduction interfaces, to allow
the uniform cost theorem to use both results with a closed axiom audit.
-/
namespace Foundations.MerkleDamgard.MDU.Transfer
open SigabaNeo Foundations Foundations.MerkleDamgard
/-! ### Blocks of the padded message -/

private theorem numBlocks_pos (q : Params) (hℓ : 0 < q.blockLen) (len : ℕ) :
    0 < numBlocks q len := by
  have h := numBlocks_spec q hℓ len
  rcases Nat.eq_zero_or_pos (numBlocks q len) with h0 | h0
  · rw [h0, zero_mul] at h; omega
  · exact h0

private theorem numBlocks_mono (q : Params) {a b : ℕ} (h : a ≤ b) :
    numBlocks q a ≤ numBlocks q b := by
  unfold numBlocks
  exact Nat.div_le_div_right (by omega)

/-! ### The length field and the injectivity of the padding -/

private theorem binEnc_inj {b s s' : ℕ} (hs : s < 2 ^ b) (hs' : s' < 2 ^ b)
    (h : binEnc b s = binEnc b s') : s = s' := by
  unfold binEnc at h
  rw [List.map_inj_left] at h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b
  · exact h i (by simp [hi])
  · have h2 : 2 ^ b ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

private theorem rep_inj : ∀ (z z' : ℕ) (a a' : List Bool),
    List.replicate z false ++ true :: a = List.replicate z' false ++ true :: a' → a = a'
  | 0, 0, a, a', h => by simpa using h
  | _ + 1, 0, a, a', h => by simp [List.replicate_succ] at h
  | 0, _ + 1, a, a', h => by simp [List.replicate_succ] at h
  | z + 1, z' + 1, a, a', h => rep_inj z z' a a' (by simpa [List.replicate_succ] using h)

private theorem pad_inj (q : Params) {M M' : List Bool} (h : pad q M = pad q M') : M = M' := by
  unfold pad padBlock at h
  have h1 : (M ++ [true] ++ List.replicate (numBlocks q M.length * q.blockLen -
        (M.length + 1 + q.lenBits)) false) ++ binEnc q.lenBits (numBlocks q M.length) =
      (M' ++ [true] ++ List.replicate (numBlocks q M'.length * q.blockLen -
        (M'.length + 1 + q.lenBits)) false) ++ binEnc q.lenBits (numBlocks q M'.length) := by
    simpa only [List.append_assoc] using h
  have h2 := List.append_inj_left' h1 (by simp [length_binEnc])
  have h3 := congrArg List.reverse h2
  simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
    List.cons_append, List.nil_append] at h3
  exact List.reverse_inj.1 (rep_inj _ _ _ _ h3)

private theorem pad_suffix (q : Params) (M : List Bool) :
    (pad q M).reverse.take q.lenBits = (binEnc q.lenBits (numBlocks q M.length)).reverse := by
  unfold pad padBlock
  rw [show M ++ ([true] ++ List.replicate (numBlocks q M.length * q.blockLen -
        (M.length + 1 + q.lenBits)) false ++ binEnc q.lenBits (numBlocks q M.length)) =
      (M ++ [true] ++ List.replicate (numBlocks q M.length * q.blockLen -
        (M.length + 1 + q.lenBits)) false) ++ binEnc q.lenBits (numBlocks q M.length) by
      simp only [List.append_assoc]]
  rw [List.reverse_append]
  exact List.take_left' (by simp [length_binEnc])

/-! ### Chains -/

private theorem inputs_concat (f : List Bool → List Bool) : ∀ (t : List Bool)
    (bs : List (List Bool)) (m : List Bool),
    inputs f t (bs ++ [m]) = inputs f t bs ++ [chain f t bs ++ m]
  | _, [], _ => rfl
  | t, b :: bs, m => by
    simp only [List.cons_append, inputs, chain]
    rw [inputs_concat f _ bs m]

private theorem chain_concat (f : List Bool → List Bool) : ∀ (t : List Bool)
    (bs : List (List Bool)) (m : List Bool), chain f t (bs ++ [m]) = f (chain f t bs ++ m)
  | _, [], _ => rfl
  | t, b :: bs, m => by
    simp only [List.cons_append, chain]
    exact chain_concat f _ bs m

private theorem rev_inputs_concat (f : List Bool → List Bool) (t : List Bool)
    (bs : List (List Bool)) (m : List Bool) :
    (inputs f t (bs ++ [m])).reverse = (chain f t bs ++ m) :: (inputs f t bs).reverse := by
  rw [inputs_concat, List.reverse_append]
  rfl

/-! ### The backward scan -/

private theorem firstDiff_mem {α : Type} [DecidableEq α] : ∀ (xs ys : List α) (x y : α),
    firstDiff xs ys = some (x, y) → x ∈ xs ∧ y ∈ ys
  | [], _, _, _, h => by simp [firstDiff] at h
  | _ :: _, [], _, _, h => by simp [firstDiff] at h
  | a :: xs, b :: ys, x, y, h => by
    simp only [firstDiff] at h
    split_ifs at h with hab
    · have := firstDiff_mem xs ys x y h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp

private theorem firstDiff_none {α : Type} [DecidableEq α] : ∀ (xs ys : List α),
    firstDiff xs ys = none → xs <+: ys ∨ ys <+: xs
  | [], _, _ => Or.inl (List.nil_prefix)
  | _ :: _, [], _ => Or.inr (List.nil_prefix)
  | a :: xs, b :: ys, h => by
    simp only [firstDiff] at h
    split_ifs at h with hab
    subst hab
    rcases firstDiff_none xs ys h with h' | h'
    · exact Or.inl (List.prefix_cons_inj a |>.2 h')
    · exact Or.inr (List.prefix_cons_inj a |>.2 h')

/-- **The walk**: along two chains with the same final value, the first differing pair of inputs
(from the ends) is a collision. -/
private theorem walk {n ℓ : ℕ} (f : List Bool → List Bool)
    (hf : ∀ x : List Bool, x.length = n + ℓ → (f x).length = n) (t t' : List Bool)
    (ht : t.length = n) (ht' : t'.length = n) (B : List (List Bool)) :
    ∀ B' : List (List Bool), (∀ m ∈ B, m.length = ℓ) → (∀ m ∈ B', m.length = ℓ) →
      chain f t B = chain f t' B' → ∀ x y : List Bool,
      firstDiff (inputs f t B).reverse (inputs f t' B').reverse = some (x, y) →
      x ≠ y ∧ f x = f y := by
  induction B using List.reverseRecOn with
  | nil => intro B' _ _ _ x y h; simp [inputs, firstDiff] at h
  | append_singleton B m ih =>
    intro B' hB hB' hc x y h
    rcases List.eq_nil_or_concat B' with rfl | ⟨B'', m', rfl⟩
    · simp [inputs, firstDiff] at h
    · simp only [List.concat_eq_append] at hB' hc h
      rw [rev_inputs_concat, rev_inputs_concat] at h
      rw [chain_concat, chain_concat] at hc
      simp only [firstDiff] at h
      split_ifs at h with hab
      · have hBi : ∀ m ∈ B, m.length = ℓ := fun m hm => hB m (by simp [hm])
        have hBi' : ∀ m ∈ B'', m.length = ℓ := fun m hm => hB' m (by simp [hm])
        have c1 := (chain_props f hf B t ht hBi).1
        have c2 := (chain_props f hf B'' t' ht' hBi').1
        have hcc : chain f t B = chain f t' B'' := by
          have := congrArg (List.take n) hab
          rwa [List.take_left' c1, List.take_left' c2] at this
        exact ih B'' hBi hBi' hcc x y h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hab, hc⟩

theorem extractSpec (q : MerkleDamgard.Params) (hq : q.Valid)
    (f : List Bool → List Bool)
    (hf : ∀ x : List Bool, x.length = q.chainLen + q.blockLen → (f x).length = q.chainLen)
    (M M' : List Bool) (hM : M.length ≤ q.maxLen) (hM' : M'.length ≤ q.maxLen) (hne : M ≠ M')
    (hcol : MerkleDamgard.mdHash q f M = MerkleDamgard.mdHash q f M') :
    ∃ x y : List Bool, MerkleDamgard.extract q f M M' = some (x, y) ∧ x ≠ y ∧
      x.length = q.chainLen + q.blockLen ∧ y.length = q.chainLen + q.blockLen ∧ f x = f y := by
  obtain ⟨hℓ, hb, hiv, hL⟩ := hq
  obtain ⟨hBf, hBl, hBn⟩ := blocks_pad q hℓ M
  obtain ⟨hBf', hBl', hBn'⟩ := blocks_pad q hℓ M'
  have cp := chain_props f hf _ q.iv hiv hBl
  have cp' := chain_props f hf _ q.iv hiv hBl'
  cases hfd : extract q f M M' with
  | some p =>
    obtain ⟨x, y⟩ := p
    have hw := walk f hf q.iv q.iv hiv hiv _ _ hBl hBl' hcol x y hfd
    have hm := firstDiff_mem _ _ x y hfd
    exact ⟨x, y, rfl, hw.1, cp.2.1 x (List.mem_reverse.1 hm.1),
      cp'.2.1 y (List.mem_reverse.1 hm.2), hw.2⟩
  | none =>
    exfalso
    apply hne
    have hpre := firstDiff_none _ _ hfd
    -- both block lists are nonempty
    have hu := numBlocks_pos q hℓ M.length
    have hu' := numBlocks_pos q hℓ M'.length
    obtain ⟨Bi, m, hB⟩ : ∃ Bi m, blocks q (pad q M) = Bi ++ [m] := by
      rcases List.eq_nil_or_concat (blocks q (pad q M)) with h | h
      · rw [h] at hBn; simp at hBn; omega
      · obtain ⟨L, b, h⟩ := h; exact ⟨L, b, by simpa using h⟩
    obtain ⟨Bi', m', hB'⟩ : ∃ Bi m, blocks q (pad q M') = Bi ++ [m] := by
      rcases List.eq_nil_or_concat (blocks q (pad q M')) with h | h
      · rw [h] at hBn'; simp at hBn'; omega
      · obtain ⟨L, b, h⟩ := h; exact ⟨L, b, by simpa using h⟩
    have hml : m.length = q.blockLen := hBl m (by rw [hB]; simp)
    have hml' : m'.length = q.blockLen := hBl' m' (by rw [hB']; simp)
    have hBi : ∀ m ∈ Bi, m.length = q.blockLen := fun m hm => hBl m (by rw [hB]; simp [hm])
    have hBi' : ∀ m ∈ Bi', m.length = q.blockLen := fun m hm => hBl' m (by rw [hB']; simp [hm])
    have c1 := (chain_props f hf Bi q.iv hiv hBi).1
    have c2 := (chain_props f hf Bi' q.iv hiv hBi').1
    -- the last inputs agree
    have hhead : chain f q.iv Bi ++ m = chain f q.iv Bi' ++ m' := by
      rw [hB, hB', rev_inputs_concat, rev_inputs_concat] at hpre
      rcases hpre with h | h
      · exact (List.cons_prefix_cons.1 h).1
      · exact (List.cons_prefix_cons.1 h).1.symm
    have hmm : m = m' := by
      have := congrArg (List.drop q.chainLen) hhead
      rwa [List.drop_left' c1, List.drop_left' c2] at this
    -- so do the length fields, hence the numbers of blocks
    have hs : (pad q M).reverse.take q.lenBits = (pad q M').reverse.take q.lenBits := by
      rw [← hBf, ← hBf', hB, hB', List.flatten_append, List.flatten_append, List.reverse_append,
        List.reverse_append, List.flatten_singleton, List.flatten_singleton,
        List.take_append_of_le_length (by simp [hml, hb]),
        List.take_append_of_le_length (by simp [hml', hb]), hmm]
    rw [pad_suffix, pad_suffix] at hs
    have huu : numBlocks q M.length = numBlocks q M'.length :=
      binEnc_inj (lt_of_le_of_lt (numBlocks_mono q hM) hL)
        (lt_of_le_of_lt (numBlocks_mono q hM') hL) (List.reverse_inj.1 hs)
    -- the scans have the same length, so they are equal
    have hlen : (inputs f q.iv (blocks q (pad q M))).reverse.length =
        (inputs f q.iv (blocks q (pad q M'))).reverse.length := by
      simp only [List.length_reverse, length_inputs, hBn, hBn', huu]
    have heq : (inputs f q.iv (blocks q (pad q M))).reverse =
        (inputs f q.iv (blocks q (pad q M'))).reverse := by
      rcases hpre with h | h
      · exact h.eq_of_length hlen
      · exact (h.eq_of_length hlen.symm).symm
    have hBB : blocks q (pad q M) = blocks q (pad q M') := by
      rw [← cp.2.2, ← cp'.2.2, List.reverse_inj.1 heq]
    apply pad_inj q
    rw [← hBf, ← hBf', hBB]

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

theorem secure (q : MerkleDamgard.Params) (hq : q.Valid)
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
          extractSpec q hq (f Λ) (hfl Λ hΛ) M M' hM hM' hne hcol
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

end Foundations.MerkleDamgard.MDU.Transfer
