import Definitions.Def_Foundations_Impl_Yao_Hybrid

/-!
# Yao's garbled circuits: the ideal side of a step and the last hybrid

For the hybrids of `Def_Foundations_Impl_Yao_Hybrid`:

* `stepAns_ideal`: step `i` with a uniform random function is **hybrid `i + 1`**. The rows using
  the inactive key of wire `i` that still carry a plaintext token `P` in hybrid `i` are
  `R_i(z) ⊕ m ⊕ P`; shifting the random function `R_i` by `P` at the point `z` (a bijection of
  the hybrid randomness, `shiftEquiv`) turns them into the rows `R_i(z) ⊕ m` of hybrid `i + 1`.
  The points of distinct rows and positions are distinct (`pt_injective`, which needs `s ≤ 2^ι`).
* `hyb_last` (in `Def_Foundations_Impl_Yao_Last`): hybrid `W` does not depend on the input.
-/

namespace Foundations.Yao

open SigabaNeo Garbling Cslib

/-! ### XOR algebra -/

theorem alg_left (a P m : List Bool) (ha : a.length = P.length) (hm : m.length = P.length) :
    xorW (xorW (xorW a P) m) P = xorW a m := by
  induction P generalizing a m with
  | nil =>
    rw [List.length_nil, List.length_eq_zero_iff] at ha hm
    subst ha hm; rfl
  | cons y P ih =>
    cases a with
    | nil => simp at ha
    | cons x a =>
      cases m with
      | nil => simp at hm
      | cons z m =>
        show xor (xor (xor x y) z) y :: xorW (xorW (xorW a P) m) P = xor x z :: xorW a m
        rw [ih a m (by simpa using ha) (by simpa using hm)]
        cases x <;> cases y <;> cases z <;> rfl

theorem alg_right (m c P : List Bool) (hm : m.length = P.length) (hc : c.length = P.length) :
    xorW (xorW m (xorW c P)) P = xorW m c := by
  induction P generalizing m c with
  | nil =>
    rw [List.length_nil, List.length_eq_zero_iff] at hm hc
    subst hm hc; rfl
  | cons y P ih =>
    cases m with
    | nil => simp at hm
    | cons x m =>
      cases c with
      | nil => simp at hc
      | cons z c =>
        show xor (xor x (xor z y)) y :: xorW (xorW m (xorW c P)) P = xor x z :: xorW m c
        rw [ih m c (by simpa using hm) (by simpa using hc)]
        cases x <;> cases y <;> cases z <;> rfl

theorem xorW_zerosW' (a : List Bool) {L : ℕ} (h : a.length = L) : xorW a (zerosW L) = a := by
  subst h; exact xorW_zerosW a

/-! ### Shifting a random function -/

/-- Pointwise XOR of two functions of `Funs`. -/
def xorF {ι κ : ℕ} (R D : Fn ι κ) : Fn ι κ := fun y t => xor (R y t) (D y t)

theorem xorF_xorF {ι κ : ℕ} (R D : Fn ι κ) : xorF (xorF R D) D = R := by
  funext y t; simp [xorF]

theorem rfW_xorF {ι κ : ℕ} (R D : Fn ι κ) (z : List Bool) :
    rfW (xorF R D) z = xorW (rfW R z) (PRF.funWord (D (PRF.wordFun (ι + 3) z))) := by
  unfold rfW xorF PRF.funWord xorW
  apply List.ext_getElem (by simp)
  intro t h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_zipWith]

/-- The function `D` whose word values are `c`: `D(y) = c(y)` (read as `κ + 1` bits). -/
def fnOf {ι κ : ℕ} (c : List Bool → List Bool) : Fn ι κ :=
  fun y => PRF.wordFun (κ + 1) (c (PRF.funWord y))

theorem funWord_fnOf {ι κ : ℕ} (c : List Bool → List Bool) (z : List Bool) (hz : z.length = ι + 3)
    (hc : (c z).length = κ + 1) :
    PRF.funWord ((fnOf (ι := ι) (κ := κ) c) (PRF.wordFun (ι + 3) z)) = c z := by
  unfold fnOf
  have h1 : PRF.funWord (PRF.wordFun (ι + 3) z) = z := by
    rw [← hz]; exact PRF.funWord_wordFun z
  rw [h1, ← hc]
  exact PRF.funWord_wordFun (c z)

/-! ### The shift of step `i` -/

section Shift

variable (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool) (f : Circuit)
  (v : ℕ → Bool) (i : ℕ)

/-- The key of value `u` on wire `w` is the inactive key of wire `i`. -/
def isI (w : ℕ) (u : Bool) : Bool := decide (w = i ∧ u = !v i)

/-- What the shift adds at the point of gate `k`, row `(a, b)`, position `pos`: the plaintext of
the row, if the row carries one in hybrid `i` and the inactive key of wire `i` is its key at this
position (the first such position), else zeros. -/
def shiftVal (ρ : Rand p κ) (k : ℕ) (a b pos : Bool) : List Bool :=
  if (idl v i (rd p.inputs k (f.gates.getD k (0, 0)).1)
        (xor a (rOf ρ (rd p.inputs k (f.gates.getD k (0, 0)).1))) ||
      idl v i (rd p.inputs k (f.gates.getD k (0, 0)).2)
        (xor b (rOf ρ (rd p.inputs k (f.gates.getD k (0, 0)).2)))) = false ∧
    (if pos then
      isI v i (rd p.inputs k (f.gates.getD k (0, 0)).2)
          (xor b (rOf ρ (rd p.inputs k (f.gates.getD k (0, 0)).2))) = true ∧
        isI v i (rd p.inputs k (f.gates.getD k (0, 0)).1)
          (xor a (rOf ρ (rd p.inputs k (f.gates.getD k (0, 0)).1))) = false
    else isI v i (rd p.inputs k (f.gates.getD k (0, 0)).1)
          (xor a (rOf ρ (rd p.inputs k (f.gates.getD k (0, 0)).1))) = true) then
    tokOf (rOf ρ) (kOf ρ) (p.inputs + 1 + k)
      (!(xor a (rOf ρ (rd p.inputs k (f.gates.getD k (0, 0)).1)) &&
        xor b (rOf ρ (rd p.inputs k (f.gates.getD k (0, 0)).2))))
  else zerosW (κ + 1)

open Classical in
/-- The shift as a word function: `shiftVal` at the points of the gates, zeros elsewhere. -/
noncomputable def shiftW (ρ : Rand p κ) (z : List Bool) : List Bool :=
  if h : ∃ q : ℕ × Bool × Bool × Bool, q.1 < p.gates ∧ z = pt ι q.1 q.2.1 q.2.2.1 q.2.2.2 then
    shiftVal p κ f v i ρ (Classical.choose h).1 (Classical.choose h).2.1 (Classical.choose h).2.2.1
      (Classical.choose h).2.2.2
  else zerosW (κ + 1)

theorem shiftW_pt (hs : p.gates ≤ 2 ^ ι) (ρ : Rand p κ) {k : ℕ} (hk : k < p.gates)
    (a b pos : Bool) : shiftW p ι κ f v i ρ (pt ι k a b pos) = shiftVal p κ f v i ρ k a b pos := by
  have h : ∃ q : ℕ × Bool × Bool × Bool, q.1 < p.gates ∧
      pt ι k a b pos = pt ι q.1 q.2.1 q.2.2.1 q.2.2.2 := ⟨(k, a, b, pos), hk, rfl⟩
  unfold shiftW
  rw [dite_eq_left h]
  obtain ⟨hq, he⟩ := Classical.choose_spec h
  obtain ⟨h1, h2, h3, h4⟩ := pt_injective (by omega) (by omega) he
  rw [← h1, ← h2, ← h3, ← h4]

theorem length_shiftVal (hf : IsCircuit p f) (ρ : Rand p κ) {k : ℕ} (hk : k < p.gates)
    (a b pos : Bool) : (shiftVal p κ f v i ρ k a b pos).length = κ + 1 := by
  have hT : ∀ u : Bool, (tokOf (rOf ρ) (kOf ρ) (p.inputs + 1 + k) u).length = κ + 1 := fun u => by
    simp [tokOf, length_kOf ρ (show p.inputs + 1 + k < nW p by unfold nW; omega)]
  have key : ∀ (c : Prop) [Decidable c] (u : Bool),
      (if c then tokOf (rOf ρ) (kOf ρ) (p.inputs + 1 + k) u else zerosW (κ + 1)).length = κ + 1 := by
    intro c _ u
    split
    · exact hT u
    · exact length_zerosW _
  exact key _ _

theorem length_shiftW (hf : IsCircuit p f) (ρ : Rand p κ) (z : List Bool) :
    (shiftW p ι κ f v i ρ z).length = κ + 1 := by
  unfold shiftW
  split_ifs with h
  · exact length_shiftVal p κ f v i hf ρ (Classical.choose_spec h).1 _ _ _
  · exact length_zerosW _

/-- **The shift of step `i`**: `R_i ↦ R_i ⊕ shift(ρ)`, a bijection of the hybrid randomness. -/
noncomputable def shiftEquiv (j : Fin (nW p)) : HR p ι κ ≃ HR p ι κ where
  toFun σ := (σ.1, Function.update σ.2 j (xorF (σ.2 j) (fnOf (shiftW p ι κ f v i σ.1))))
  invFun σ := (σ.1, Function.update σ.2 j (xorF (σ.2 j) (fnOf (shiftW p ι κ f v i σ.1))))
  left_inv σ := by simp [xorF_xorF]
  right_inv σ := by simp [xorF_xorF]

end Shift

/-! ### The rows of step `i` after the shift -/

/-- The row identity behind the shift, in the abstract: `x₀, x₁` are `R_i` at the two points,
`m₀, m₁` the masks of hybrid `i`, `P` the plaintext, `iA, iB` whether the two keys are the inactive
key of wire `i`, `dI` the flag of hybrid `i`. -/
theorem row_shift_abstract (iA iB dI : Bool) (x0 x1 m0 m1 P : List Bool) (L : ℕ)
    (h0 : x0.length = L) (h1 : x1.length = L) (h2 : m0.length = L) (h3 : m1.length = L)
    (hP : P.length = L) :
    (if dI = true then
        xorW (if iA = true then xorW x0 (if dI = false ∧ iA = true then P else zerosW L) else m0)
          (if iB = true then xorW x1 (if dI = false ∧ (iB = true ∧ iA = false) then P else zerosW L)
            else m1)
      else xorW (xorW (if iA = true then xorW x0 (if dI = false ∧ iA = true then P else zerosW L)
            else m0)
          (if iB = true then xorW x1 (if dI = false ∧ (iB = true ∧ iA = false) then P else zerosW L)
            else m1)) P) =
      (if (dI || iA || iB) = true then
        xorW (if iA = true then x0 else m0) (if iB = true then x1 else m1)
      else xorW (xorW (if iA = true then x0 else m0) (if iB = true then x1 else m1)) P) := by
  cases iA <;> cases iB <;> cases dI <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, and_true, and_false,
      true_and, false_and, Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, ite_true,
      ite_false, and_self, not_false_eq_true, not_true_eq_false]
  all_goals first
    | rfl
    | (rw [xorW_zerosW' _ h0, xorW_zerosW' _ h1]; done)
    | (rw [xorW_zerosW' _ h0]; done)
    | (rw [xorW_zerosW' _ h1]; done)
    | exact alg_left _ _ _ (h0.trans hP.symm) (h3.trans hP.symm)
    | exact alg_left _ _ _ (h0.trans hP.symm) (h1.trans hP.symm)
    | exact alg_right _ _ _ (h2.trans hP.symm) (h1.trans hP.symm)
    | (rw [xorW_zerosW' _ h1]; exact alg_left _ _ _ (h0.trans hP.symm) (h1.trans hP.symm))

/-! ### Step `i`, ideal side: hybrid `i + 1` -/

section StepIdeal

variable (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool) (f : Circuit)
  (v : ℕ → Bool)

theorem maskH_shift (j : Fin (nW p)) (σ : HR p ι κ) :
    maskH F v j (shiftEquiv p ι κ f v j j σ) = maskH F v j σ := by
  funext w u z
  unfold maskH
  by_cases hid : idl v j w u = true
  · rw [if_pos hid, if_pos hid]
    have hw : w < j.val := by simp [idl] at hid; exact hid.2
    unfold rfOf
    split_ifs with h
    · show rfW (Function.update σ.2 j _ ⟨w, h⟩) z = _
      rw [Function.update_of_ne]
      intro he; rw [← he] at hw; simp at hw
    · rfl
  · rw [if_neg hid, if_neg hid]; rfl

theorem maskS_shift (j : Fin (nW p)) (σ : HR p ι κ) (h : List Bool → List Bool) (w : ℕ) (u : Bool)
    (z : List Bool) :
    maskS F v j h (shiftEquiv p ι κ f v j j σ) w u z =
      if isI v j w u = true then h z else maskH F v j σ w u z := by
  unfold maskS isI
  rw [maskH_shift]
  simp only [decide_eq_true_eq]

theorem idl_succ (j : ℕ) (w : ℕ) (u : Bool) : idl v (j + 1) w u = (idl v j w u || isI v j w u) := by
  unfold idl isI
  by_cases hw : w = j
  · subst hw; cases u <;> cases v w <;> simp
  · have : ¬ (w = j ∧ u = !v j) := fun h => hw h.1
    rw [decide_eq_false this, Bool.or_false]
    by_cases hu : u = v w
    · simp [hu]
    · simp only [ne_eq, hu, not_false_eq_true, true_and, decide_eq_decide]; omega

theorem maskH_succ (j : Fin (nW p)) (σ : HR p ι κ) (w : ℕ) (u : Bool) (z : List Bool) :
    maskH F v (j + 1) σ w u z =
      if isI v j w u = true then rfW (σ.2 j) z else maskH F v j σ w u z := by
  unfold maskH
  rw [idl_succ]
  by_cases hI : isI v j w u = true
  · rw [hI, Bool.or_true, if_pos rfl, if_pos rfl]
    unfold isI at hI
    obtain ⟨rfl, -⟩ := of_decide_eq_true hI
    simp [rfOf, j.isLt]
  · rw [Bool.eq_false_iff.mpr hI, Bool.or_false]
    rfl

/-- **After the shift, step `i` with `R_i` is hybrid `i + 1`**, pointwise. -/
theorem stepView_shift (hF : FLen ι κ F) (hf : IsCircuit p f) (hs : p.gates ≤ 2 ^ ι)
    (j : Fin (nW p)) (σ : HR p ι κ) :
    stepView p ι κ F f v j (rfW ((shiftEquiv p ι κ f v j j σ).2 j)) (shiftEquiv p ι κ f v j j σ) =
      hybView p ι κ F f v (j + 1) σ := by
  have h2 : (shiftEquiv p ι κ f v j j σ).2 j = xorF (σ.2 j) (fnOf (shiftW p ι κ f v j σ.1)) := by
    show Function.update σ.2 j _ j = _
    rw [Function.update_self]
  have h1 : (shiftEquiv p ι κ f v j j σ).1 = σ.1 := rfl
  unfold stepView hybView viewW
  rw [h2, h1]
  have htab : tables ι p.inputs (rOf σ.1)
      (maskS F v j (rfW (xorF (σ.2 j) (fnOf (shiftW p ι κ f v j σ.1)))) (shiftEquiv p ι κ f v j j σ))
      (tokOf (rOf σ.1) (kOf σ.1)) (idl v j) 0 f.gates =
      tables ι p.inputs (rOf σ.1) (maskH F v (j + 1) σ) (tokOf (rOf σ.1) (kOf σ.1)) (idl v (j + 1))
        0 f.gates := by
    apply tables_congr
    intro k hk a b
    simp only [Nat.zero_add]
    have hk' : k < p.gates := hf.1 ▸ hk
    have hgk : f.gates.getD k (0, 0) = f.gates[k] := by simp [List.getD_eq_getElem?_getD, hk]
    have hA := rd_lt p.inputs k f.gates[k].1
    have hB := rd_lt p.inputs k f.gates[k].2
    have hmlen : ∀ w u z, w < nW p → z.length = ι + 3 → (maskH F v j σ w u z).length = κ + 1 := by
      intro w u z hw hz
      unfold maskH
      split
      · exact length_rfW _ _
      · exact hF _ _ (length_kOf σ.1 hw u) hz
    have hsh : ∀ (pos : Bool), rfW (xorF (σ.2 j) (fnOf (shiftW p ι κ f v j σ.1)))
        (pt ι k a b pos) = xorW (rfW (σ.2 j) (pt ι k a b pos)) (shiftVal p κ f v j σ.1 k a b pos) := by
      intro pos
      rw [rfW_xorF, funWord_fnOf _ _ (length_pt _ _ _ _ _) (length_shiftW p ι κ f v j hf σ.1 _),
        shiftW_pt p ι κ f v j hs σ.1 hk']
    unfold row
    simp only [maskS_shift, maskH_succ, idl_succ, hsh]
    unfold shiftVal
    simp only [hgk, Bool.false_eq_true, ite_false, ite_true]
    have hor : ∀ x y z w : Bool, ((x || z) || (y || w)) = ((x || y) || z || w) := by
      intro x y z w; cases x <;> cases y <;> cases z <;> cases w <;> rfl
    rw [hor]
    exact row_shift_abstract _ _ _ _ _ _ _ _ (κ + 1) (length_rfW _ _) (length_rfW _ _)
      (hmlen _ _ _ (by unfold nW; omega) (length_pt _ _ _ _ _))
      (hmlen _ _ _ (by unfold nW; omega) (length_pt _ _ _ _ _))
      (by simp [tokOf, length_kOf σ.1 (show p.inputs + 1 + k < nW p by unfold nW; omega)])
  rw [htab]

/-- **Step `i` with a uniform random function is hybrid `i + 1`.** -/
theorem stepAns_ideal (hF : FLen ι κ F) (hf : IsCircuit p f) (hs : p.gates ≤ 2 ^ ι)
    (j : Fin (nW p)) :
    ((unif (Fn ι κ)).bind fun R => stepAns p ι κ F f v j (rfW R)) = hyb p ι κ F f v (j + 1) := by
  rw [stepAns_ideal_resample]
  unfold hyb
  have : hybView p ι κ F f v (j + 1) =
      (fun σ => stepView p ι κ F f v j (rfW (σ.2 j)) σ) ∘ shiftEquiv p ι κ f v j j := by
    funext σ
    exact (stepView_shift p ι κ F f v hF hf hs j σ).symm
  rw [this, unif_map_equiv]

end StepIdeal

end Foundations.Yao
