import Definitions.Def_WE_IsingCut

open SigabaNeo AdvancedEncryption.WE.CircuitSAT AdvancedEncryption.WE.IsingCut Finset

/-! ### Concrete 3-variable UNSAT 3-CNF NAND circuit (`n = 3, s = 41`) -/

private def unsat3CNF : Circuit 3 41 := fun j =>
  match j.val with
  |  0 => (⟨ 1, by omega⟩, ⟨ 0, by omega⟩)
  |  1 => (⟨ 2, by omega⟩, ⟨ 0, by omega⟩)
  |  2 => (⟨ 3, by omega⟩, ⟨ 0, by omega⟩)
  |  3 => (⟨ 1, by omega⟩, ⟨ 2, by omega⟩)
  |  4 => (⟨ 7, by omega⟩, ⟨ 0, by omega⟩)
  |  5 => (⟨ 8, by omega⟩, ⟨ 3, by omega⟩)
  |  6 => (⟨ 1, by omega⟩, ⟨ 2, by omega⟩)
  |  7 => (⟨10, by omega⟩, ⟨ 0, by omega⟩)
  |  8 => (⟨11, by omega⟩, ⟨ 6, by omega⟩)
  |  9 => (⟨ 1, by omega⟩, ⟨ 5, by omega⟩)
  | 10 => (⟨13, by omega⟩, ⟨ 0, by omega⟩)
  | 11 => (⟨14, by omega⟩, ⟨ 3, by omega⟩)
  | 12 => (⟨ 1, by omega⟩, ⟨ 5, by omega⟩)
  | 13 => (⟨16, by omega⟩, ⟨ 0, by omega⟩)
  | 14 => (⟨17, by omega⟩, ⟨ 6, by omega⟩)
  | 15 => (⟨ 4, by omega⟩, ⟨ 2, by omega⟩)
  | 16 => (⟨19, by omega⟩, ⟨ 0, by omega⟩)
  | 17 => (⟨20, by omega⟩, ⟨ 3, by omega⟩)
  | 18 => (⟨ 4, by omega⟩, ⟨ 2, by omega⟩)
  | 19 => (⟨22, by omega⟩, ⟨ 0, by omega⟩)
  | 20 => (⟨23, by omega⟩, ⟨ 6, by omega⟩)
  | 21 => (⟨ 4, by omega⟩, ⟨ 5, by omega⟩)
  | 22 => (⟨25, by omega⟩, ⟨ 0, by omega⟩)
  | 23 => (⟨26, by omega⟩, ⟨ 3, by omega⟩)
  | 24 => (⟨ 4, by omega⟩, ⟨ 5, by omega⟩)
  | 25 => (⟨28, by omega⟩, ⟨ 0, by omega⟩)
  | 26 => (⟨29, by omega⟩, ⟨ 6, by omega⟩)
  | 27 => (⟨ 9, by omega⟩, ⟨12, by omega⟩)
  | 28 => (⟨31, by omega⟩, ⟨ 0, by omega⟩)
  | 29 => (⟨15, by omega⟩, ⟨18, by omega⟩)
  | 30 => (⟨33, by omega⟩, ⟨ 0, by omega⟩)
  | 31 => (⟨21, by omega⟩, ⟨24, by omega⟩)
  | 32 => (⟨35, by omega⟩, ⟨ 0, by omega⟩)
  | 33 => (⟨27, by omega⟩, ⟨30, by omega⟩)
  | 34 => (⟨37, by omega⟩, ⟨ 0, by omega⟩)
  | 35 => (⟨32, by omega⟩, ⟨34, by omega⟩)
  | 36 => (⟨39, by omega⟩, ⟨ 0, by omega⟩)
  | 37 => (⟨36, by omega⟩, ⟨38, by omega⟩)
  | 38 => (⟨41, by omega⟩, ⟨ 0, by omega⟩)
  | 39 => (⟨40, by omega⟩, ⟨42, by omega⟩)
  |  _ => (⟨43, by omega⟩, ⟨ 0, by omega⟩)

private lemma unsat3CNF_unsat (x : Fin 3 → Bool) : ¬ Satisfies unsat3CNF x := by
  have hx : x = ![x 0, x 1, x 2] := by
    funext i; fin_cases i <;> rfl
  rw [hx]
  unfold Satisfies
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-! ### Self-contained soundness: max cut `6*s + 2` implies satisfiability -/

private lemma local_nand_imp (x y z f : Bool) :
    triCutBool x z f + triCutBool y z f + triCutBool x y z = 6 →
      (z != f) = !((x != f) && (y != f)) := by
  cases x <;> cases y <;> cases z <;> cases f <;> decide

private lemma bne_comm_true (a b : Bool) (h : (a != b) = true) : true = (b != a) := by
  cases a <;> cases b <;> simp_all

private def pState {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool) (k : ℕ) : List Bool × Bool :=
  (φ.gates.take k).foldl estep (true :: List.ofFn x, true)

private lemma pState_succ {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool) {k : ℕ} (hk : k < s) :
    pState φ x (k + 1) = estep (pState φ x k) ((φ ⟨k, hk⟩).1.val, (φ ⟨k, hk⟩).2.val) := by
  have hl : k < φ.gates.length := by simp [Circuit.gates, hk]
  unfold pState
  rw [List.take_add_one, List.getElem?_eq_getElem hl]
  simp [Circuit.gates, List.foldl_append]

private lemma pState_len {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool) {k : ℕ} (hk : k ≤ s) :
    (pState φ x k).1.length = n + 1 + k := by
  induction k with
  | zero => simp [pState]
  | succ k ih =>
    rw [pState_succ φ x (by omega)]
    simp only [estep, List.length_append, List.length_singleton, ih (by omega)]
    omega

private lemma pState_mono {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool)
    {k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ s) {m : ℕ} (hm : m < n + 1 + k) :
    (pState φ x k').1.getD m true = (pState φ x k).1.getD m true := by
  induction k' with
  | zero =>
    have h0 : k = 0 := by omega
    subst h0; rfl
  | succ t ih =>
    by_cases hkt : k = t + 1
    · subst hkt; rfl
    · rw [pState_succ φ x (by omega)]
      simp only [estep]
      have hlen : (pState φ x t).1.length = n + 1 + t := pState_len φ x (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
      exact ih (by omega) (by omega)

private lemma max_cut_imp_sat {n s : ℕ} (hs : 0 < s) (φ : Circuit n s)
    (σ : Fin (n + 2 + s) → Bool) (hmax : isingCut φ hs σ = 6 * s + 2) :
    ∃ x : Fin n → Bool, Satisfies φ x := by
  obtain ⟨hFT, hOut, hgates⟩ := (isingCut_eq_max_iff φ hs σ).mp hmax
  set b := σ (vFalse n s)
  set x : Fin n → Bool := fun i => σ (vInput i) != b
  have hwire : ∀ (w : ℕ) (hw : w < n + 1 + s),
      (pState φ x s).1.getD w true = (σ ⟨w + 1, by omega⟩ != b) := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro hw
      by_cases hw0 : w = 0
      · subst hw0
        rw [pState_mono φ x (Nat.zero_le s) (le_refl s) (by omega)]
        change true = (σ (vTrue n s) != σ (vFalse n s))
        exact bne_comm_true _ _ hFT
      · by_cases hwn : w < n + 1
        · let i : Fin n := ⟨w - 1, by omega⟩
          have hwi : w = i.val + 1 := by simp [i]; omega
          have hfin : (⟨w + 1, by omega⟩ : Fin (n + 2 + s)) = vInput i := by
            ext; simp [vInput, i]; omega
          rw [hfin, pState_mono φ x (Nat.zero_le s) (le_refl s) (by omega)]
          conv_lhs => rw [hwi]
          simp [pState, List.getD_eq_getElem?_getD, x, vInput]
        · let j : Fin s := ⟨w - (n + 1), by omega⟩
          have hwj : w = n + 1 + j.val := by simp [j]; omega
          have hvg : (⟨w + 1, by omega⟩ : Fin (n + 2 + s)) = vGate j := by
            ext; simp [vGate, j]; omega
          rw [hvg]
          conv_lhs => rw [hwj]
          rw [pState_mono φ x (by omega : j.val + 1 ≤ s) (le_refl s) (by omega),
              pState_succ φ x j.isLt]
          simp only [estep]
          have hlen : (pState φ x j.val).1.length = n + 1 + j.val := pState_len φ x (by omega)
          conv_lhs => rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
          simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          have heff : ∀ u : Fin (n + 1 + s),
              (pState φ x j.val).1.getD u.val true = (σ (effWire j u) != b) := by
            intro u
            unfold effWire
            split_ifs with hu
            · rw [← pState_mono φ x (by omega : j.val ≤ s) (le_refl s) hu]
              exact ih u.val (by omega) (by omega)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
              simp only [Option.getD_none]
              change true = (σ (vTrue n s) != σ (vFalse n s))
              exact bne_comm_true _ _ hFT
          rw [heff (φ j).1, heff (φ j).2]
          have hgj := hgates j
          simp only [gateCut] at hgj
          have hg := local_nand_imp _ _ _ _ hgj
          exact hg.symm
  refine ⟨x, ?_⟩
  unfold Satisfies evalGates
  have hfull : pState φ x s = φ.gates.foldl estep (true :: List.ofFn x, true) := by
    unfold pState; rw [List.take_of_length_le (by simp [Circuit.gates])]
  rw [← hfull]
  obtain ⟨t, ht⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hlast : (pState φ x s).2 = (pState φ x s).1.getD (n + s) true := by
    subst ht
    rw [pState_succ φ x (by omega)]
    simp only [estep]
    have hlen : (pState φ x t).1.length = n + 1 + t := pState_len φ x (by omega)
    conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    have hidx : n + (t + 1) - (pState φ x t).1.length = 0 := by omega
    simp [hidx]
  rw [hlast, hwire (n + s) (by omega)]
  have hv : (⟨n + s + 1, by omega⟩ : Fin (n + 2 + s)) = vOut hs := by ext; simp [vOut]; omega
  rw [hv]
  exact hOut

/-! ### Quarter-integral Metric-LP witness on `unsat3CNF` -/

private inductive Tag
  | const (b : Bool)
  | lit (i : Fin 3) (p : Bool)
  | clause (s0 s1 s2 pos : Bool)
  deriving DecidableEq

private def negTag : Tag → Tag
  | Tag.const b => Tag.const (!b)
  | Tag.lit i p => Tag.lit i (!p)
  | Tag.clause s0 s1 s2 pos => Tag.clause s0 s1 s2 (!pos)

private def clauseBit (s0 s1 s2 : Bool) (i : Fin 3) : Bool :=
  match i.val with
  | 0 => s0
  | 1 => s1
  | _ => !s2

/-- `4 * y(u, v)` taking values in `{0, 1, 2, 3, 4}`. -/
private def d4 : Tag → Tag → ℕ
  | Tag.const b1, Tag.const b2 => if b1 = b2 then 0 else 4
  | Tag.const _, Tag.lit _ _ => 2
  | Tag.const b, Tag.clause _ _ _ pos => if b = pos then 1 else 3
  | Tag.lit _ _, Tag.const _ => 2
  | Tag.lit i p, Tag.lit j q => if i = j then (if p = q then 0 else 4) else 2
  | Tag.lit i p, Tag.clause s0 s1 s2 pos =>
      if (p == clauseBit s0 s1 s2 i) = pos then 1 else 3
  | Tag.clause _ _ _ pos, Tag.const b => if b = pos then 1 else 3
  | Tag.clause s0 s1 s2 pos, Tag.lit i p =>
      if (p == clauseBit s0 s1 s2 i) = pos then 1 else 3
  | Tag.clause a0 a1 a2 p1, Tag.clause b0 b1 b2 p2 =>
      if a0 = b0 ∧ a1 = b1 ∧ a2 = b2 then (if p1 = p2 then 0 else 4) else 2

private lemma d4_self (a : Tag) : d4 a a = 0 := by
  cases a <;> simp [d4]

private lemma d4_symm (a b : Tag) : d4 a b = d4 b a := by
  cases a <;> cases b <;> simp only [d4] <;> (try split_ifs) <;> simp_all

private lemma d4_le_four (a b : Tag) : d4 a b ≤ 4 := by
  cases a <;> cases b <;> simp only [d4] <;> (try split_ifs) <;> omega

private lemma d4_neg_bool (p c pos : Bool) :
    (if (((!p) == c) = pos) then 1 else 3) = 4 - (if ((p == c) = pos) then 1 else 3) := by
  cases p <;> cases c <;> cases pos <;> decide

private lemma d4_neg_bool_pos (p c pos : Bool) :
    (if ((p == c) = !pos) then 1 else 3) = 4 - (if ((p == c) = pos) then 1 else 3) := by
  cases p <;> cases c <;> cases pos <;> decide

private lemma d4_neg (a b : Tag) : d4 (negTag a) b = 4 - d4 a b := by
  cases a with
  | const b1 =>
    cases b with
    | const b2 => cases b1 <;> cases b2 <;> simp [negTag, d4]
    | lit i p => simp [negTag, d4]
    | clause s0 s1 s2 pos => cases b1 <;> cases pos <;> simp [negTag, d4]
  | lit i p =>
    cases b with
    | const b2 => simp [negTag, d4]
    | lit j q =>
      by_cases hij : i = j
      · subst hij; cases p <;> cases q <;> simp [negTag, d4]
      · simp [negTag, d4, hij]
    | clause s0 s1 s2 pos =>
      simp only [negTag, d4]
      exact d4_neg_bool p (clauseBit s0 s1 s2 i) pos
  | clause a0 a1 a2 p1 =>
    cases b with
    | const b2 => cases b2 <;> cases p1 <;> simp [negTag, d4]
    | lit j q =>
      simp only [negTag, d4]
      exact d4_neg_bool_pos q (clauseBit a0 a1 a2 j) p1
    | clause b0 b1 b2 p2 =>
      by_cases h : a0 = b0 ∧ a1 = b1 ∧ a2 = b2
      · cases p1 <;> cases p2 <;> simp [negTag, d4, h]
      · simp [negTag, d4, h]

private lemma d4_eq_zero {a b : Tag} (h : d4 a b = 0) : a = b := by
  cases a <;> cases b <;> simp only [d4] at h <;> (try split_ifs at h) <;> simp_all

private lemma bool_ne_imp_eq_not {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private lemma d4_eq_four {a b : Tag} (h : d4 a b = 4) : b = negTag a := by
  cases a with
  | const b1 =>
    cases b with
    | const b2 =>
      by_cases h1 : b1 = b2
      · simp [d4, h1] at h
      · simp [negTag, bool_ne_imp_eq_not h1]
    | lit _ _ => simp [d4] at h
    | clause _ _ _ _ => simp only [d4] at h; split_ifs at h <;> omega
  | lit i p =>
    cases b with
    | const _ => simp [d4] at h
    | lit j q =>
      by_cases h1 : i = j
      · subst h1
        by_cases h2 : p = q
        · simp [d4, h2] at h
        · simp [negTag, bool_ne_imp_eq_not h2]
      · simp [d4, h1] at h
    | clause _ _ _ _ => simp only [d4] at h; split_ifs at h <;> omega
  | clause a0 a1 a2 p1 =>
    cases b with
    | const _ => simp only [d4] at h; split_ifs at h <;> omega
    | lit _ _ => simp only [d4] at h; split_ifs at h <;> omega
    | clause b0 b1 b2 p2 =>
      by_cases h1 : a0 = b0 ∧ a1 = b1 ∧ a2 = b2
      · rcases h1 with ⟨rfl, rfl, rfl⟩
        by_cases h2 : p1 = p2
        · simp [d4, h2] at h
        · simp [negTag, bool_ne_imp_eq_not h2]
      · simp [d4, h1] at h

private def isClause : Tag → Bool
  | Tag.clause _ _ _ _ => true
  | _ => false

private lemma d4_odd_ne_clause {a b : Tag} (h : d4 a b = 1 ∨ d4 a b = 3) :
    isClause a ≠ isClause b := by
  rcases h with h | h <;>
    cases a <;> cases b <;> simp only [d4, isClause] at h ⊢ <;> (try split_ifs at h) <;>
      (try omega) <;> decide

private lemma d4_tri_le (a b c : Tag) : d4 a b ≤ d4 b c + d4 c a := by
  have hle := d4_le_four a b
  by_cases hbc0 : d4 b c = 0
  · have hEq := d4_eq_zero hbc0; subst hEq; rw [d4_symm]; omega
  by_cases hca0 : d4 c a = 0
  · have hEq := d4_eq_zero hca0; subst hEq; rw [d4_symm]; omega
  by_cases hab4 : d4 a b = 4
  · have hb := d4_eq_four hab4
    subst hb
    rw [d4_neg, d4_symm c a]
    have hac := d4_le_four a c
    omega
  by_cases hab3 : d4 a b = 3
  · by_cases h11 : d4 b c = 1 ∧ d4 c a = 1
    · have h1 := d4_odd_ne_clause (Or.inr hab3)
      have h2 := d4_odd_ne_clause (Or.inl h11.1)
      have h3 := d4_odd_ne_clause (Or.inl h11.2)
      cases ha : isClause a <;> cases hb : isClause b <;> cases hc : isClause c <;> simp_all
    · omega
  omega

private lemma d4_tri_sum (a b c : Tag) : d4 a b + d4 b c + d4 c a ≤ 8 := by
  have h1 := d4_tri_le b c (negTag a)
  rw [d4_symm c (negTag a), d4_neg, d4_neg] at h1
  have hle1 := d4_le_four a c
  have hle2 := d4_le_four a b
  rw [d4_symm a c] at h1 hle1
  omega

private def vTag (v : Fin 46) : Tag :=
  match v.val with
  |  0 => Tag.const false
  |  1 => Tag.const true
  |  2 => Tag.lit 0 true
  |  3 => Tag.lit 1 true
  |  4 => Tag.lit 2 true
  |  5 => Tag.lit 0 false
  |  6 => Tag.lit 1 false
  |  7 => Tag.lit 2 false
  |  8 => Tag.clause false false false true
  |  9 => Tag.clause false false false false
  | 10 => Tag.const true
  | 11 => Tag.clause false false true true
  | 12 => Tag.clause false false true false
  | 13 => Tag.const true
  | 14 => Tag.clause false true false true
  | 15 => Tag.clause false true false false
  | 16 => Tag.const true
  | 17 => Tag.clause false true true true
  | 18 => Tag.clause false true true false
  | 19 => Tag.const true
  | 20 => Tag.clause true false false true
  | 21 => Tag.clause true false false false
  | 22 => Tag.const true
  | 23 => Tag.clause true false true true
  | 24 => Tag.clause true false true false
  | 25 => Tag.const true
  | 26 => Tag.clause true true false true
  | 27 => Tag.clause true true false false
  | 28 => Tag.const true
  | 29 => Tag.clause true true true true
  | 30 => Tag.clause true true true false
  | 31 => Tag.const true
  | 32 => Tag.const false
  | 33 => Tag.const true
  | 34 => Tag.const false
  | 35 => Tag.const true
  | 36 => Tag.const false
  | 37 => Tag.const true
  | 38 => Tag.const false
  | 39 => Tag.const true
  | 40 => Tag.const false
  | 41 => Tag.const true
  | 42 => Tag.const false
  | 43 => Tag.const true
  | 44 => Tag.const false
  |  _ => Tag.const true

private def yFrac (u v : Fin 46) : ℚ := (d4 (vTag u) (vTag v) : ℚ) / 4

private def d4Gate (j : Fin 41) : ℕ :=
  let a := effWire j (unsat3CNF j).1
  let b := effWire j (unsat3CNF j).2
  let z := vGate j
  let f := vFalse 3 41
  (d4 (vTag a) (vTag z) + d4 (vTag z) (vTag f) + d4 (vTag f) (vTag a)) +
  (d4 (vTag b) (vTag z) + d4 (vTag z) (vTag f) + d4 (vTag f) (vTag b)) +
  (d4 (vTag a) (vTag b) + d4 (vTag b) (vTag z) + d4 (vTag z) (vTag a))

private def d4Total : ℕ :=
  d4 (vTag (vFalse 3 41)) (vTag (vTrue 3 41)) +
  d4 (vTag (vOut (by decide : 0 < 41))) (vTag (vFalse 3 41)) +
  ∑ j : Fin 41, d4Gate j

private lemma d4Total_eq : d4Total = 992 := by decide

theorem solution :
    ∃ (n s : ℕ) (hs : 0 < s) (φ : Circuit n s),
      (∀ x : Fin n → Bool, ¬ Satisfies φ x) ∧
      (∀ σ : Fin (n + 2 + s) → Bool, isingCut φ hs σ < 6 * s + 2) ∧
      (∃ y : Fin (n + 2 + s) → Fin (n + 2 + s) → ℚ,
        IsMetricCut y ∧ isingCutFrac φ hs y = (6 * s + 2 : ℚ)) := by
  refine ⟨3, 41, by decide, unsat3CNF, unsat3CNF_unsat, ?_, ⟨yFrac, ?_, ?_⟩⟩
  · intro σ
    have hle := isingCut_le unsat3CNF (by decide : 0 < 41) σ
    by_contra hlt
    have heq : isingCut unsat3CNF (by decide : 0 < 41) σ = 6 * 41 + 2 := by omega
    obtain ⟨x, hx⟩ := max_cut_imp_sat (by decide : 0 < 41) unsat3CNF σ heq
    exact unsat3CNF_unsat x hx
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u; simp [yFrac, d4_self]
    · intro u v; simp [yFrac, d4_symm]
    · intro u v
      have h4 : (d4 (vTag u) (vTag v) : ℚ) ≤ 4 := by exact_mod_cast d4_le_four (vTag u) (vTag v)
      have h0 : (0 : ℚ) ≤ (d4 (vTag u) (vTag v) : ℚ) := Nat.cast_nonneg _
      unfold yFrac
      constructor <;> linarith
    · intro u v w
      have h8 : (d4 (vTag u) (vTag v) : ℚ) + (d4 (vTag v) (vTag w) : ℚ) +
          (d4 (vTag w) (vTag u) : ℚ) ≤ 8 := by
        exact_mod_cast d4_tri_sum (vTag u) (vTag v) (vTag w)
      unfold yFrac
      linarith
    · intro u v w
      have htri : (d4 (vTag u) (vTag v) : ℚ) ≤
          (d4 (vTag v) (vTag w) : ℚ) + (d4 (vTag w) (vTag u) : ℚ) := by
        exact_mod_cast d4_tri_le (vTag u) (vTag v) (vTag w)
      unfold yFrac
      linarith
  · have hsum : ∑ j : Fin 41, gateCutFrac unsat3CNF yFrac j =
        ((∑ j : Fin 41, d4Gate j : ℕ) : ℚ) / 4 := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [gateCutFrac, triCutFrac, yFrac, d4Gate]
      push_cast
      ring
    unfold isingCutFrac
    rw [hsum]
    have htotal : yFrac (vFalse 3 41) (vTrue 3 41) +
        yFrac (vOut (by decide : 0 < 41)) (vFalse 3 41) +
        ((∑ j : Fin 41, d4Gate j : ℕ) : ℚ) / 4 = (d4Total : ℚ) / 4 := by
      unfold yFrac d4Total
      push_cast
      ring
    rw [htotal, d4Total_eq]
    norm_num
