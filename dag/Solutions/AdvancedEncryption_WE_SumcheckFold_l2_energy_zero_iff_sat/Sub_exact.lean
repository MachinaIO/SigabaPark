import Definitions.Def_WE_SumcheckFold

open SigabaNeo AdvancedEncryption.WE.CircuitSAT AdvancedEncryption.WE.SumcheckFold

private lemma estep_fst (v : List Bool) (c : Bool) (a b : ℕ) :
    (estep (v, c) (a, b)).1 = v ++ [!(v.getD a true && v.getD b true)] := by
  simp [estep, List.getD_eq_getElem?_getD]

private lemma estep_snd (v : List Bool) (c : Bool) (a b : ℕ) :
    (estep (v, c) (a, b)).2 = !(v.getD a true && v.getD b true) := by
  simp [estep, List.getD_eq_getElem?_getD]

private lemma foldl_estep_length (gs : GateList) (v : List Bool) (b : Bool) :
    (gs.foldl estep (v, b)).1.length = v.length + gs.length := by
  induction gs generalizing v b with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons]
    simp only [estep, List.length_cons]
    rw [ih]
    simp [List.length_append]
    omega

private lemma foldl_estep_prefix (gs : GateList) (v : List Bool) (b : Bool) (m : ℕ)
    (hm : m < v.length) :
    (gs.foldl estep (v, b)).1.getD m true = v.getD m true := by
  induction gs generalizing v b with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons]
    simp only [estep]
    rw [ih _ _ (by simp; omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hm, ← List.getD_eq_getElem?_getD]

private lemma append_singleton_getD (v : List Bool) (out : Bool) :
    out = (v ++ [out]).getD v.length true := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl v.length)]
  simp

private lemma foldl_estep_snd (gs : GateList) (v : List Bool) (b : Bool) (hgs : gs ≠ []) :
    (gs.foldl estep (v, b)).2 =
      (gs.foldl estep (v, b)).1.getD (v.length + gs.length - 1) true := by
  induction gs generalizing v b with
  | nil => exact absurd rfl hgs
  | cons g gs ih =>
    cases gs with
    | nil =>
      rcases g with ⟨a, c⟩
      have hlen : v.length + [(a, c)].length - 1 = v.length := by simp
      rw [hlen, List.foldl_cons, List.foldl_nil, estep_fst, estep_snd]
      exact append_singleton_getD v _
    | cons g' gs' =>
      rw [List.foldl_cons]
      simp only [estep]
      rw [ih _ _ (List.cons_ne_nil g' gs')]
      congr 1
      simp [List.length_append]
      omega

private def prefixWires {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool) (k : ℕ) : List Bool :=
  ((φ.gates.take k).foldl estep (true :: List.ofFn x, true)).1

private lemma prefixWires_length {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool)
    (k : ℕ) (hk : k ≤ s) :
    (prefixWires φ x k).length = n + 1 + k := by
  unfold prefixWires
  rw [foldl_estep_length]
  simp [Circuit.gates, List.length_take]
  omega

private lemma evalWireList_eq_prefix_drop {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool)
    (k : ℕ) (hk : k ≤ s) (m : ℕ) (hm : m < n + 1 + k) :
    (evalWireList φ x).getD m true = (prefixWires φ x k).getD m true := by
  unfold evalWireList prefixWires
  conv_lhs => rw [← List.take_append_drop k φ.gates, List.foldl_append]
  have hlen : ((φ.gates.take k).foldl estep (true :: List.ofFn x, true)).1.length = n + 1 + k :=
    prefixWires_length φ x k hk
  exact foldl_estep_prefix (φ.gates.drop k) _ _ m (by omega)

private lemma take_succ_gates {n s : ℕ} (φ : Circuit n s) (k : ℕ) (hk : k < s) :
    φ.gates.take (k + 1) = φ.gates.take k ++ [((φ ⟨k, hk⟩).1.val, (φ ⟨k, hk⟩).2.val)] := by
  apply List.ext_getElem
  · simp [Circuit.gates]; omega
  · intro i h1 h2
    by_cases hi : i < k
    · rw [List.getElem_take, List.getElem_append_left (by simp [Circuit.gates]; omega),
          List.getElem_take]
    · have hik : i = k := by simp [Circuit.gates] at h1; omega
      subst hik
      rw [List.getElem_take, List.getElem_append_right (by simp [Circuit.gates])]
      simp [Circuit.gates]

private lemma evalWireList_zero {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool) :
    (evalWireList φ x).getD 0 true = true := by
  unfold evalWireList
  rw [foldl_estep_prefix _ _ _ 0 (by simp)]
  simp

private lemma evalWireList_input {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool) (i : Fin n) :
    (evalWireList φ x).getD (i.val + 1) true = x i := by
  unfold evalWireList
  rw [foldl_estep_prefix _ _ _ (i.val + 1) (by simp)]
  simp [List.getD_eq_getElem?_getD]

private lemma prefixWires_effWire {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool)
    (j : Fin s) (idx : Fin (n + 1 + s)) :
    (prefixWires φ x j.val).getD idx.val true =
      (evalWireList φ x).getD (effWire j idx).val true := by
  unfold effWire
  split_ifs with h
  · exact (evalWireList_eq_prefix_drop φ x j.val (by omega) idx.val h).symm
  · have hlen : (prefixWires φ x j.val).length = n + 1 + j.val :=
      prefixWires_length φ x j.val (by omega)
    dsimp only
    rw [evalWireList_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

private lemma evalWireList_gate {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool) (j : Fin s) :
    (evalWireList φ x).getD (n + 1 + j.val) true =
      !((evalWireList φ x).getD (effWire j (φ j).1).val true &&
        (evalWireList φ x).getD (effWire j (φ j).2).val true) := by
  have hj1 : j.val + 1 ≤ s := j.isLt
  rw [evalWireList_eq_prefix_drop φ x (j.val + 1) hj1 (n + 1 + j.val) (by omega)]
  have hv_len : (prefixWires φ x j.val).length = n + 1 + j.val :=
    prefixWires_length φ x j.val (by omega)
  rcases hst : (φ.gates.take j.val).foldl estep (true :: List.ofFn x, true) with ⟨v, c⟩
  have hv : v = prefixWires φ x j.val := by unfold prefixWires; rw [hst]
  unfold prefixWires
  rw [take_succ_gates φ j.val j.isLt, List.foldl_append, List.foldl_cons, List.foldl_nil, hst]
  rw [estep_fst]
  have hlen : v.length = n + 1 + j.val := by rw [hv, hv_len]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  have hsub : n + 1 + j.val - v.length = 0 := by omega
  rw [hsub]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  rw [hv, prefixWires_effWire φ x j (φ j).1, prefixWires_effWire φ x j (φ j).2]

private lemma boolToInt_bool_eq (b : Bool) : boolToInt b * (boolToInt b - 1) = 0 := by
  cases b <;> rfl

private lemma boolToInt_nand_eq (a b : Bool) :
    boolToInt (!(a && b)) + boolToInt a * boolToInt b - 1 = 0 := by
  cases a <;> cases b <;> rfl

private lemma boolToInt_eq_one_iff (b : Bool) : boolToInt b = 1 ↔ b = true := by
  cases b <;> simp [boolToInt]

private lemma l2Energy_nonneg {n s : ℕ} (hs : 0 < s) (φ : Circuit n s)
    (w : Fin (n + 1 + s) → ℤ) : 0 ≤ l2Energy φ hs w := by
  unfold l2Energy
  refine add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) ?_) ?_) (sq_nonneg _)
  · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem solution
    {n s : ℕ} (hs : 0 < s) (φ : Circuit n s) :
    ((∃ w : Fin (n + 1 + s) → ℤ, l2Energy φ hs w = 0) ↔ (∃ x : Fin n → Bool, Satisfies φ x)) ∧
      (∀ w : Fin (n + 1 + s) → ℤ, 0 ≤ l2Energy φ hs w) := by
  refine ⟨⟨?_, ?_⟩, l2Energy_nonneg hs φ⟩
  · rintro ⟨w, hw⟩
    unfold l2Energy at hw
    have h1 : 0 ≤ (w ⟨0, by omega⟩ - 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ∑ i : Fin n, (w ⟨i.val + 1, by have := i.isLt; omega⟩ *
        (w ⟨i.val + 1, by have := i.isLt; omega⟩ - 1)) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h3 : 0 ≤ ∑ j : Fin s, (w ⟨n + 1 + j.val, by have := j.isLt; omega⟩ +
        w (effWire j (φ j).1) * w (effWire j (φ j).2) - 1) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h4 : 0 ≤ (w ⟨n + s, by omega⟩ - 1) ^ 2 := sq_nonneg _
    have hz1 : (w ⟨0, by omega⟩ - 1) ^ 2 = 0 := by omega
    have hz2 : ∑ i : Fin n, (w ⟨i.val + 1, by have := i.isLt; omega⟩ *
        (w ⟨i.val + 1, by have := i.isLt; omega⟩ - 1)) ^ 2 = 0 := by omega
    have hz3 : ∑ j : Fin s, (w ⟨n + 1 + j.val, by have := j.isLt; omega⟩ +
        w (effWire j (φ j).1) * w (effWire j (φ j).2) - 1) ^ 2 = 0 := by omega
    have hz4 : (w ⟨n + s, by omega⟩ - 1) ^ 2 = 0 := by omega
    have hw0 : w ⟨0, by omega⟩ = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hz1)
    have hws : w ⟨n + s, by omega⟩ = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hz4)
    have hwi : ∀ i : Fin n, w ⟨i.val + 1, by have := i.isLt; omega⟩ = 0 ∨
        w ⟨i.val + 1, by have := i.isLt; omega⟩ = 1 := by
      intro i
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz2 i
        (Finset.mem_univ i)
      have hmul := sq_eq_zero_iff.mp hsq
      rcases mul_eq_zero.mp hmul with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    have hwj : ∀ j : Fin s, w ⟨n + 1 + j.val, by have := j.isLt; omega⟩ =
        1 - w (effWire j (φ j).1) * w (effWire j (φ j).2) := by
      intro j
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz3 j
        (Finset.mem_univ j)
      have hsub := sq_eq_zero_iff.mp hsq
      omega
    let x : Fin n → Bool := fun i => decide (w ⟨i.val + 1, by have := i.isLt; omega⟩ = 1)
    have hmatch : ∀ m : ℕ, (hm : m < n + 1 + s) → w ⟨m, hm⟩ = evalTrace φ x ⟨m, hm⟩ := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm
        by_cases hm0 : m = 0
        · subst hm0
          simp only [evalTrace, evalWireList_zero, boolToInt, ite_true]
          exact hw0
        · by_cases hmn : m < n + 1
          · let i : Fin n := ⟨m - 1, by omega⟩
            have him : i.val + 1 = m := by dsimp [i]; omega
            have hi_eq : (⟨m, hm⟩ : Fin (n + 1 + s)) = ⟨i.val + 1, by have := i.isLt; omega⟩ :=
              Fin.ext him.symm
            rw [hi_eq]
            simp only [evalTrace, evalWireList_input, x]
            rcases hwi i with h | h
            · simp [h, boolToInt]
            · simp [h, boolToInt]
          · let j : Fin s := ⟨m - (n + 1), by omega⟩
            have hjm : n + 1 + j.val = m := by dsimp [j]; omega
            have hj_eq : (⟨m, hm⟩ : Fin (n + 1 + s)) = ⟨n + 1 + j.val, by have := j.isLt; omega⟩ :=
              Fin.ext hjm.symm
            rw [hj_eq, hwj j]
            have hlt1 : (effWire j (φ j).1).val < m := by
              by_cases h : (φ j).1.val < n + 1 + j.val
              · simp only [effWire, h, ite_true]; omega
              · simp only [effWire, h, ite_false]; omega
            have hlt2 : (effWire j (φ j).2).val < m := by
              by_cases h : (φ j).2.val < n + 1 + j.val
              · simp only [effWire, h, ite_true]; omega
              · simp only [effWire, h, ite_false]; omega
            have he1 := ih (effWire j (φ j).1).val hlt1 (effWire j (φ j).1).isLt
            have he2 := ih (effWire j (φ j).2).val hlt2 (effWire j (φ j).2).isLt
            rw [Fin.eta] at he1 he2
            rw [he1, he2]
            simp only [evalTrace, evalWireList_gate]
            have hnand := boolToInt_nand_eq
              ((evalWireList φ x).getD (effWire j (φ j).1).val true)
              ((evalWireList φ x).getD (effWire j (φ j).2).val true)
            omega
    refine ⟨x, ?_⟩
    unfold Satisfies evalGates
    have hne : φ.gates ≠ [] := by
      simp [Circuit.gates, List.ofFn_eq_nil_iff]
      omega
    rw [foldl_estep_snd φ.gates (true :: List.ofFn x) true hne]
    have hidx : (true :: List.ofFn x).length + φ.gates.length - 1 = n + s := by
      simp [Circuit.gates]
    rw [hidx]
    have hout : evalTrace φ x ⟨n + s, by omega⟩ = 1 := by
      rw [← hmatch (n + s) (by omega)]
      exact hws
    exact (boolToInt_eq_one_iff _).mp hout
  · rintro ⟨x, hx⟩
    refine ⟨evalTrace φ x, ?_⟩
    unfold l2Energy
    have h0 : evalTrace φ x ⟨0, by omega⟩ = 1 := by
      simp only [evalTrace, evalWireList_zero, boolToInt, ite_true]
    have hi : ∀ i : Fin n,
        (evalTrace φ x ⟨i.val + 1, by have := i.isLt; omega⟩ *
          (evalTrace φ x ⟨i.val + 1, by have := i.isLt; omega⟩ - 1)) ^ 2 = 0 := by
      intro i
      simp only [evalTrace, evalWireList_input, boolToInt_bool_eq]
      norm_num
    have hj : ∀ j : Fin s,
        (evalTrace φ x ⟨n + 1 + j.val, by have := j.isLt; omega⟩ +
          evalTrace φ x (effWire j (φ j).1) * evalTrace φ x (effWire j (φ j).2) - 1) ^ 2 = 0 := by
      intro j
      simp only [evalTrace, evalWireList_gate, boolToInt_nand_eq]
      norm_num
    have hs_out : evalTrace φ x ⟨n + s, by omega⟩ = 1 := by
      unfold Satisfies evalGates at hx
      have hne : φ.gates ≠ [] := by
        simp [Circuit.gates, List.ofFn_eq_nil_iff]
        omega
      rw [foldl_estep_snd φ.gates (true :: List.ofFn x) true hne] at hx
      have hidx : (true :: List.ofFn x).length + φ.gates.length - 1 = n + s := by
        simp [Circuit.gates]
      rw [hidx] at hx
      exact (boolToInt_eq_one_iff _).mpr hx
    rw [h0, hs_out, Finset.sum_eq_zero (fun i _ => hi i), Finset.sum_eq_zero (fun j _ => hj j)]
    norm_num
