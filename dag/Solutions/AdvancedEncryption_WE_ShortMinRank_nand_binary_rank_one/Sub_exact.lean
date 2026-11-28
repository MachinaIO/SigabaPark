import Definitions.Def_WE_ShortMinRank

open SigabaNeo AdvancedEncryption.WE.CircuitSAT AdvancedEncryption.WE.ShortMinRank

private def boolToInt (b : Bool) : ℤ :=
  if b then 1 else 0

private lemma boolToInt_nand (b₁ b₂ : Bool) :
    boolToInt b₁ * boolToInt b₂ + boolToInt (!(b₁ && b₂)) = 1 := by
  cases b₁ <;> cases b₂ <;> rfl

private lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (k : ℕ) (d : α) (hk : k < l₁.length) :
    (l₁ ++ l₂).getD k d = l₁.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma getD_append_right {α : Type*} (l₁ l₂ : List α) (k : ℕ) (d : α) (hk : l₁.length ≤ k) :
    (l₁ ++ l₂).getD k d = l₂.getD (k - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

private lemma getD_out_of_bounds {α : Type*} (l : List α) (k : ℕ) (d : α) (hk : l.length ≤ k) :
    l.getD k d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk, Option.getD_none]

private lemma effWire_val {n s : ℕ} (j : Fin s) (idx : Fin (n + 1 + s)) :
    (effWire j idx).val = if idx.val < n + 1 + j.val then idx.val else 0 := by
  unfold effWire zeroIdx
  split <;> rfl

private lemma foldl_estep_spec (gs : GateList) (v : List Bool) (b : Bool)
    (hvpos : 0 < v.length) (hv0 : v.getD 0 true = true) :
    (gs.foldl estep (v, b)).1.length = v.length + gs.length ∧
    (∀ k < v.length, (gs.foldl estep (v, b)).1.getD k true = v.getD k true) ∧
    (∀ (j : ℕ) (hj : j < gs.length),
      (gs.foldl estep (v, b)).1.getD (v.length + j) true =
        !((gs.foldl estep (v, b)).1.getD (if (gs[j]).1 < v.length + j then (gs[j]).1 else 0) true &&
          (gs.foldl estep (v, b)).1.getD (if (gs[j]).2 < v.length + j then (gs[j]).2 else 0) true)) ∧
    (0 < gs.length →
      (gs.foldl estep (v, b)).1.getD (v.length + gs.length - 1) true = (gs.foldl estep (v, b)).2) := by
  induction gs generalizing v b with
  | nil =>
    simp
  | cons g gs ih =>
    let bit := !(v.getD g.1 true && v.getD g.2 true)
    let v' := v ++ [bit]
    have hv'len : v'.length = v.length + 1 := by simp [v']
    have hv'pos : 0 < v'.length := by omega
    have hv'0 : v'.getD 0 true = true := by
      rw [getD_append_left v [bit] 0 true hvpos, hv0]
    have hfold : (g :: gs).foldl estep (v, b) = gs.foldl estep (v', bit) := by
      rw [List.foldl_cons]
      rfl
    rw [hfold]
    obtain ⟨hlen, hpref, hgates, hlast⟩ := ih v' bit hv'pos hv'0
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · intro k hk
      rw [hpref k (by omega), getD_append_left v [bit] k true hk]
    · intro j hj
      cases j with
      | zero =>
        have hread : ∀ idx : ℕ,
            (gs.foldl estep (v', bit)).1.getD (if idx < v.length then idx else 0) true =
              v.getD idx true := by
          intro idx
          by_cases hidx : idx < v.length
          · simp only [hidx, ite_true]
            rw [hpref idx (by omega), getD_append_left v [bit] idx true hidx]
          · simp only [hidx, ite_false]
            rw [hpref 0 hv'pos, hv'0, getD_out_of_bounds v idx true (by omega)]
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [hread g.1, hread g.2, hpref v.length (by omega),
          getD_append_right v [bit] v.length true le_rfl]
        simp [bit]
      | succ j' =>
        have hj' : j' < gs.length := Nat.lt_of_succ_lt_succ hj
        have hidx_eq : v.length + (j' + 1) = v'.length + j' := by omega
        simp only [List.getElem_cons_succ, hidx_eq]
        exact hgates j' hj'
    · intro _
      cases gs with
      | nil =>
        simp only [List.foldl_nil, List.length_cons, List.length_nil, Nat.add_sub_cancel]
        rw [getD_append_right v [bit] v.length true le_rfl]
        simp [bit]
      | cons g' gs' =>
        have hpos' : 0 < (g' :: gs').length := Nat.succ_pos _
        have heq : v.length + (g :: g' :: gs').length - 1 = v'.length + (g' :: gs').length - 1 := by
          simp only [List.length_cons]
          omega
        rw [heq]
        exact hlast hpos'

theorem solution
    (n s : ℕ) (hs : 0 < s) (φ : Circuit n s) (x : Fin n → Bool) (hsat : Satisfies φ x) :
    ∃ w : Fin (n + 1 + s) → ℤ,
      (∀ i, w i = 0 ∨ w i = 1) ∧
      (∀ i j, outerProd w i j = 0 ∨ outerProd w i j = 1) ∧
      ValidNandMatrix φ hs (outerProd w) := by
  let v₀ : List Bool := true :: List.ofFn x
  have hv₀_len : v₀.length = n + 1 := by simp [v₀]
  have hv₀_pos : 0 < v₀.length := by omega
  have hv₀_0 : v₀.getD 0 true = true := by simp [v₀]
  have hgs_len : φ.gates.length = s := by simp [Circuit.gates]
  obtain ⟨_, hpref, hgates, hlast⟩ := foldl_estep_spec φ.gates v₀ true hv₀_pos hv₀_0
  let res := φ.gates.foldl estep (v₀, true)
  let w : Fin (n + 1 + s) → ℤ := fun i => boolToInt (res.1.getD i.val true)
  have hw_bin : ∀ i, w i = 0 ∨ w i = 1 := by
    intro i
    dsimp [w]
    cases res.1.getD i.val true <;> simp [boolToInt]
  have hw0 : w (zeroIdx n s) = 1 := by
    dsimp [w, zeroIdx, res]
    rw [hpref 0 hv₀_pos, hv₀_0]
    rfl
  refine ⟨w, hw_bin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rcases hw_bin i with hi | hi <;> rcases hw_bin j with hj | hj <;> simp [outerProd, hi, hj]
  · simp [outerProd, hw0]
  · intro i
    rcases hw_bin i with hi | hi <;> simp [outerProd, hw0, hi]
  · intro i
    simp [outerProd, mul_comm]
  · intro j
    have hj : j.val < φ.gates.length := by omega
    have hgate := hgates j.val hj
    have hget : φ.gates[j.val] = ((φ j).1.val, (φ j).2.val) := by
      simp [Circuit.gates]
    rw [hget, hv₀_len] at hgate
    have hval : res.1.getD (gateIdx (n := n) j).val true =
        !(res.1.getD (eff1 φ j).val true && res.1.getD (eff2 φ j).val true) := by
      simpa [res, gateIdx, eff1, eff2, effWire_val] using hgate
    simp only [outerProd, hw0, one_mul]
    dsimp [w]
    rw [hval]
    exact boolToInt_nand _ _
  · have hsat' : res.2 = true := by
      simpa [res, v₀, Satisfies, evalGates] using hsat
    have hlast' := hlast (by omega)
    have hout_idx : v₀.length + φ.gates.length - 1 = (outIdx n s).val := by
      dsimp [outIdx]
      omega
    rw [hout_idx] at hlast'
    have hout : res.1.getD (outIdx n s).val true = true := by
      simpa [res, hsat'] using hlast'
    simp only [outerProd, hw0, one_mul]
    dsimp [w]
    rw [hout]
    rfl
