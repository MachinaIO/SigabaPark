import Definitions.Def_WE_IsingCut

open SigabaNeo AdvancedEncryption.WE.CircuitSAT AdvancedEncryption.WE.IsingCut Finset

private lemma local_nand_iff (x y z f : Bool) :
    triCutBool x z f + triCutBool y z f + triCutBool x y z = 6 ↔
      (z != f) = !((x != f) && (y != f)) := by
  cases x <;> cases y <;> cases z <;> cases f <;> decide

private lemma bne_not_not (a b : Bool) : ((!a) != (!b)) = (a != b) := by
  cases a <;> cases b <;> rfl

private lemma xor_bne_cancel (u b : Bool) : (Bool.xor u b != b) = u := by
  cases u <;> cases b <;> rfl

private lemma bne_xor_cancel (u b : Bool) : Bool.xor (u != b) b = u := by
  cases u <;> cases b <;> rfl

private lemma bne_comm_true (a b : Bool) (h : (a != b) = true) : true = (b != a) := by
  cases a <;> cases b <;> simp_all

private def prefixState {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool) (k : ℕ) :
    List Bool × Bool :=
  (φ.gates.take k).foldl estep (true :: List.ofFn x, true)

private lemma gates_take_succ {n s : ℕ} (φ : Circuit n s) {k : ℕ} (hk : k < s) :
    φ.gates.take (k + 1) = φ.gates.take k ++ [((φ ⟨k, hk⟩).1.val, (φ ⟨k, hk⟩).2.val)] := by
  have hl : k < φ.gates.length := by simp [Circuit.gates, hk]
  rw [List.take_add_one, List.getElem?_eq_getElem hl]
  simp [Circuit.gates]

private lemma prefixState_succ {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool)
    {k : ℕ} (hk : k < s) :
    prefixState φ x (k + 1) =
      estep (prefixState φ x k) ((φ ⟨k, hk⟩).1.val, (φ ⟨k, hk⟩).2.val) := by
  unfold prefixState
  rw [gates_take_succ φ hk, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma prefixState_length {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool)
    {k : ℕ} (hk : k ≤ s) :
    (prefixState φ x k).1.length = n + 1 + k := by
  induction k with
  | zero => simp [prefixState]
  | succ k ih =>
    rw [prefixState_succ φ x (by omega)]
    simp only [estep, List.length_append, List.length_singleton, ih (by omega)]
    omega

private lemma prefixState_getD_mono {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool)
    {k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ s) {m : ℕ} (hm : m < n + 1 + k) :
    (prefixState φ x k').1.getD m true = (prefixState φ x k).1.getD m true := by
  induction k' with
  | zero =>
    have h0 : k = 0 := by omega
    subst h0; rfl
  | succ t ih =>
    by_cases hkt : k = t + 1
    · subst hkt; rfl
    · have hle : k ≤ t := by omega
      rw [prefixState_succ φ x (by omega)]
      simp only [estep]
      have hlen : (prefixState φ x t).1.length = n + 1 + t := prefixState_length φ x (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
      exact ih hle (by omega)

private lemma prefixState_getD_ge {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool)
    {k : ℕ} (hk : k ≤ s) {m : ℕ} (hm : n + 1 + k ≤ m) :
    (prefixState φ x k).1.getD m true = true := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [prefixState_length φ x hk]; omega)]
  rfl

private lemma prefixState_full {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool) :
    prefixState φ x s = φ.gates.foldl estep (true :: List.ofFn x, true) := by
  unfold prefixState
  rw [List.take_of_length_le (by simp [Circuit.gates])]

private lemma prefixState_init_zero {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool) :
    (prefixState φ x s).1.getD 0 true = true := by
  rw [prefixState_getD_mono φ x (Nat.zero_le s) (le_refl s) (by omega)]
  simp [prefixState]

private lemma prefixState_init_input {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool) (i : Fin n) :
    (prefixState φ x s).1.getD (i.val + 1) true = x i := by
  rw [prefixState_getD_mono φ x (Nat.zero_le s) (le_refl s) (by omega)]
  simp [prefixState, List.getD_eq_getElem?_getD]

private lemma prefixState_gate {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool) (j : Fin s) :
    (prefixState φ x s).1.getD (n + 1 + j.val) true =
      !((prefixState φ x j.val).1.getD (φ j).1.val true &&
        (prefixState φ x j.val).1.getD (φ j).2.val true) := by
  rw [prefixState_getD_mono φ x (by omega : j.val + 1 ≤ s) (le_refl s) (by omega)]
  rw [prefixState_succ φ x j.isLt]
  simp only [estep]
  have hlen : (prefixState φ x j.val).1.length = n + 1 + j.val :=
    prefixState_length φ x (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [hlen]

private lemma prefixState_last {n s : ℕ} (φ : Circuit n s) (hs : 0 < s) (x : Fin n → Bool) :
    (prefixState φ x s).2 = (prefixState φ x s).1.getD (n + s) true := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [prefixState_succ φ x (by omega)]
  simp only [estep]
  have hlen : (prefixState φ x t).1.length = n + 1 + t := prefixState_length φ x (by omega)
  conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  have hidx : n + (t + 1) - (prefixState φ x t).1.length = 0 := by omega
  simp [hidx]

private lemma effWire_eval {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool)
    (j : Fin s) (w : Fin (n + 1 + s)) :
    (prefixState φ x j.val).1.getD w.val true =
      (prefixState φ x s).1.getD ((effWire j w).val - 1) true := by
  unfold effWire
  split_ifs with h
  · simp only [Nat.add_sub_cancel]
    exact (prefixState_getD_mono φ x (by omega : j.val ≤ s) (le_refl s) h).symm
  · simp only [vTrue, Nat.sub_self]
    rw [prefixState_getD_ge φ x (by omega : j.val ≤ s) (by omega), prefixState_init_zero]

private lemma wire_eq_of_max_cut {n s : ℕ} (φ : Circuit n s) (hs : 0 < s)
    (σ : Fin (n + 2 + s) → Bool) (hmax : isingCut φ hs σ = 6 * s + 2) :
    ∀ (w : ℕ) (hw : w < n + 1 + s),
      (prefixState φ (fun i => σ (vInput i) != σ (vFalse n s)) s).1.getD w true =
        (σ ⟨w + 1, by omega⟩ != σ (vFalse n s)) := by
  obtain ⟨hFT, _, hgates⟩ := (isingCut_eq_max_iff φ hs σ).mp hmax
  set b := σ (vFalse n s)
  set x : Fin n → Bool := fun i => σ (vInput i) != b
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw
    by_cases hw0 : w = 0
    · subst hw0
      rw [prefixState_init_zero]
      change true = (σ (vTrue n s) != σ (vFalse n s))
      exact bne_comm_true _ _ hFT
    · by_cases hwn : w < n + 1
      · let i : Fin n := ⟨w - 1, by omega⟩
        have hwi : w = i.val + 1 := by simp [i]; omega
        have hfin : (⟨w + 1, by omega⟩ : Fin (n + 2 + s)) = vInput i := by
          ext; simp [vInput, i]; omega
        rw [hfin]
        conv_lhs => rw [hwi]
        rw [prefixState_init_input]
      · let j : Fin s := ⟨w - (n + 1), by omega⟩
        have hwj : w = n + 1 + j.val := by simp [j]; omega
        have hvg : (⟨w + 1, by omega⟩ : Fin (n + 2 + s)) = vGate j := by
          ext; simp [vGate, j]; omega
        rw [hvg]
        conv_lhs => rw [hwj]
        rw [prefixState_gate]
        have heff : ∀ u : Fin (n + 1 + s),
            (prefixState φ x j.val).1.getD u.val true = (σ (effWire j u) != b) := by
          intro u
          rw [effWire_eval φ x j u]
          unfold effWire
          split_ifs with hu
          · simp only [Nat.add_sub_cancel]
            exact ih u.val (by omega) (by omega)
          · simp only [vTrue, Nat.sub_self]
            rw [prefixState_init_zero]
            change true = (σ (vTrue n s) != σ (vFalse n s))
            exact bne_comm_true _ _ hFT
        rw [heff (φ j).1, heff (φ j).2]
        have hgj := hgates j
        simp only [gateCut] at hgj
        have hg := (local_nand_iff _ _ _ _).mp hgj
        exact hg.symm

private def maxCutEquiv {n s : ℕ} (hs : 0 < s) (φ : Circuit n s) :
    {σ : Fin (n + 2 + s) → Bool // isingCut φ hs σ = 6 * s + 2} ≃
      Bool × {x : Fin n → Bool // Satisfies φ x} where
  toFun := fun ⟨σ, hσ⟩ =>
    let b := σ (vFalse n s)
    let x : Fin n → Bool := fun i => σ (vInput i) != b
    have hsat : Satisfies φ x := by
      obtain ⟨_, hOut, _⟩ := (isingCut_eq_max_iff φ hs σ).mp hσ
      unfold Satisfies evalGates
      rw [← prefixState_full, prefixState_last φ hs x]
      rw [wire_eq_of_max_cut φ hs σ hσ (n + s) (by omega)]
      have hv : (⟨n + s + 1, by omega⟩ : Fin (n + 2 + s)) = vOut hs := by
        ext; simp [vOut]; omega
      rw [hv]
      exact hOut
    (b, ⟨x, hsat⟩)
  invFun := fun ⟨b, ⟨x, hx⟩⟩ =>
    let σ : Fin (n + 2 + s) → Bool := fun v =>
      if v.val = 0 then b else Bool.xor ((prefixState φ x s).1.getD (v.val - 1) true) b
    have hσ : isingCut φ hs σ = 6 * s + 2 := by
      rw [isingCut_eq_max_iff]
      have hF : σ (vFalse n s) = b := by simp [σ, vFalse]
      have hpos : ∀ (v : Fin (n + 2 + s)), 0 < v.val →
          (σ v != b) = (prefixState φ x s).1.getD (v.val - 1) true := by
        intro v hv
        have hne : v.val ≠ 0 := by omega
        dsimp only [σ]
        rw [if_neg hne, xor_bne_cancel]
      refine ⟨?_, ?_, ?_⟩
      · rw [hF]
        have hT := hpos (vTrue n s) (by simp [vTrue])
        simp only [vTrue, Nat.sub_self, prefixState_init_zero] at hT
        exact (bne_comm_true _ _ hT).symm
      · rw [hF]
        have hO := hpos (vOut hs) (by simp [vOut])
        have hsub : (vOut (n := n) hs).val - 1 = n + s := by simp [vOut]
        rw [hsub] at hO
        rw [hO, ← prefixState_last φ hs x, prefixState_full]
        exact hx
      · intro j
        simp only [gateCut]
        rw [local_nand_iff, hF]
        have hz := hpos (vGate j) (by simp [vGate])
        have hzs : (vGate (n := n) j).val - 1 = n + 1 + j.val := by simp only [vGate]; omega
        rw [hzs] at hz
        have he1 : (σ (effWire j (φ j).1) != b) =
            (prefixState φ x j.val).1.getD (φ j).1.val true := by
          rw [hpos (effWire j (φ j).1) (by unfold effWire; split_ifs <;> simp [vTrue])]
          exact (effWire_eval φ x j (φ j).1).symm
        have he2 : (σ (effWire j (φ j).2) != b) =
            (prefixState φ x j.val).1.getD (φ j).2.val true := by
          rw [hpos (effWire j (φ j).2) (by unfold effWire; split_ifs <;> simp [vTrue])]
          exact (effWire_eval φ x j (φ j).2).symm
        rw [hz, he1, he2, prefixState_gate]
    ⟨σ, hσ⟩
  left_inv := by
    rintro ⟨σ, hσ⟩
    ext v
    by_cases hv : v.val = 0
    · have hvF : v = vFalse n s := by ext; exact hv
      subst hvF
      simp [vFalse]
    · simp only [hv, ↓reduceIte]
      have hvw := wire_eq_of_max_cut φ hs σ hσ (v.val - 1) (by omega)
      have hv1 : (⟨v.val - 1 + 1, by omega⟩ : Fin (n + 2 + s)) = v := by ext; dsimp only; omega
      rw [hv1] at hvw
      rw [hvw, bne_xor_cancel]
  right_inv := by
    rintro ⟨b, ⟨x, hx⟩⟩
    apply Prod.ext
    · simp [vFalse]
    · apply Subtype.ext
      funext i
      dsimp only
      have hne : (vInput (n := n) (s := s) i).val ≠ 0 := by simp [vInput]
      have hsub : (vInput (n := n) (s := s) i).val - 1 = i.val + 1 := by simp [vInput]
      have hF0 : (vFalse n s).val = 0 := by simp [vFalse]
      rw [if_pos hF0, if_neg hne, hsub, xor_bne_cancel, prefixState_init_input]

theorem solution {n s : ℕ} (hs : 0 < s) (φ : Circuit n s) :
    (∀ σ, isingCut φ hs σ ≤ 6 * s + 2) ∧
    (∀ σ, isingCut φ hs (fun v => !σ v) = isingCut φ hs σ) ∧
    ((∃ σ, isingCut φ hs σ = 6 * s + 2) ↔ ∃ x : Fin n → Bool, Satisfies φ x) ∧
    Nonempty ({σ : Fin (n + 2 + s) → Bool // isingCut φ hs σ = 6 * s + 2} ≃
      Bool × {x : Fin n → Bool // Satisfies φ x}) := by
  refine ⟨fun σ => isingCut_le φ hs σ, ?_, ?_, ⟨maxCutEquiv hs φ⟩⟩
  · intro σ
    unfold isingCut gateCut
    simp only [bne_not_not, triCutBool_not]
  · constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨((maxCutEquiv hs φ) ⟨σ, hσ⟩).2.1, ((maxCutEquiv hs φ) ⟨σ, hσ⟩).2.2⟩
    · rintro ⟨x, hx⟩
      exact ⟨((maxCutEquiv hs φ).symm (false, ⟨x, hx⟩)).1,
             ((maxCutEquiv hs φ).symm (false, ⟨x, hx⟩)).2⟩
