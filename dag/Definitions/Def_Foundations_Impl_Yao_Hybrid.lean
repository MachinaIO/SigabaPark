import Definitions.Def_Foundations_Impl_Yao_Correct

/-!
# Yao's garbled circuits: the hybrids of the obliviousness proof

The obliviousness proof of the standard-model `Garble0` (`Def_Foundations_Impl_Yao`): wire by wire,
in the order of the wire indices (a topological order: gate `j` reads only wires `< n + 1 + j`),
the PRF under the key of the *inactive* token of the wire (the token of the value the wire does
not carry on the input `x`) is replaced by a truly random function. Hybrid `i` (`hyb … v i`, for
the wire values `v = v(x)`):

* the masks under the inactive keys of the wires `w < i` are random functions `R_w`
  (`maskH`);
* a row using such a key carries no plaintext token (`idl`, the flag of `row`): it is only
  `mask_A ⊕ mask_B`.

Hybrid `0` is the real answer `(F, X)` of the challenger (`realAns_eq_hyb0`). In hybrid `W` the
answer no longer depends on `x` (`Def_Foundations_Impl_Yao_Shift`). Between hybrids `i` and `i + 1`
stands the PRF adversary's answer `stepAns … i h`, which is hybrid `i` with the mask under the
inactive key of wire `i` given by the oracle function `h` instead:

* `stepAns_real`: with `h = F(k, ·)` for a uniform key `k`, it is hybrid `i`, since the inactive
  key of wire `i` is used nowhere else in hybrid `i` (`stepView_indep`: its token is a plaintext
  only in rows of the gate computing wire `i` that have an inactive input key `< i`, and these rows
  carry no plaintext);
* `stepAns_ideal_resample`: with `h` a uniform random function, it is the law where `R_i` itself
  is used (the step to hybrid `i + 1` is then `Def_Foundations_Impl_Yao_Shift.stepAns_ideal`).

All laws are over uniform samples of finite types (`Cslib.Probability.PMF.uniformOfFintype`).
-/

namespace Foundations.Yao

open SigabaNeo Garbling Cslib

/-- The uniform law on a finite type. -/
noncomputable abbrev unif (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  Probability.PMF.uniformOfFintype α

/-! ### Uniform laws -/

theorem unif_prod_map {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (g : α × β → γ) :
    (unif (α × β)).map g = (unif α).bind fun a => (unif β).map fun b => g (a, b) := by
  simp only [unif]
  rw [← Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  congr 1; funext a; rw [PMF.map_comp]; rfl

theorem unif_prod_map_fst {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (g : α → γ) : (unif (α × β)).map (fun q => g q.1) = (unif α).map g := by
  rw [unif_prod_map]
  have : ∀ a : α, ((unif β).map fun _ : β => g a) = PMF.pure (g a) := fun a => PMF.map_const _ _
  simp only [this]
  rfl

theorem unif_map_equiv {α β : Type} [Fintype α] [Nonempty α] (e : α ≃ α) (g : α → β) :
    (unif α).map (g ∘ e) = (unif α).map g := by
  rw [← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv]

/-- **Resampling an unused coordinate.** If `H ω x` ignores the coordinate `get ω` of `ω` (a lens
`get`/`set`), drawing `x` afresh is the same as using `get ω`. -/
theorem unif_resample {Ω X β : Type} [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X]
    (get : Ω → X) (set : Ω → X → Ω) (h1 : ∀ ω x, get (set ω x) = x) (h2 : ∀ ω, set ω (get ω) = ω)
    (h3 : ∀ ω x y, set (set ω x) y = set ω y) (H : Ω → X → β)
    (hH : ∀ ω x y, H (set ω y) x = H ω x) :
    ((unif X).bind fun x => (unif Ω).map fun ω => H ω x) = (unif Ω).map fun ω => H ω (get ω) := by
  let E : X × Ω ≃ X × Ω :=
    { toFun := fun q => (get q.2, set q.2 q.1)
      invFun := fun q => (get q.2, set q.2 q.1)
      left_inv := fun q => by simp [h1, h3, h2]
      right_inv := fun q => by simp [h1, h3, h2] }
  have hl : ((unif X).bind fun x => (unif Ω).map fun ω => H ω x) =
      (unif (X × Ω)).map fun q => H q.2 q.1 := by rw [unif_prod_map]
  rw [hl, ← unif_map_equiv E]
  have : ((fun q : X × Ω => H q.2 q.1) ∘ E) = fun q => H q.2 (get q.2) := by
    funext q; simp only [Function.comp_apply, E, Equiv.coe_fn_mk]; exact hH _ _ _
  rw [this, unif_prod_map]
  simp only [PMF.bind_const]

/-! ### XOR algebra on words of one length -/

/-- The word of `m` zeros. -/
def zerosW (m : ℕ) : List Bool := List.replicate m false

theorem xorW_comm : ∀ (a b : List Bool), xorW a b = xorW b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by
    simp only [xorW, List.zipWith_cons_cons, Bool.xor_comm x y, List.cons.injEq, true_and]
    exact xorW_comm a b

theorem xorW_zerosW : ∀ (a : List Bool), xorW a (zerosW a.length) = a
  | [] => rfl
  | x :: a => by
    simp only [xorW, zerosW, List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
      Bool.xor_false, List.cons.injEq, true_and]
    exact xorW_zerosW a

theorem xorW_cancel_right (a c : List Bool) (h : a.length = c.length) :
    xorW (xorW a c) c = a := by
  rw [xorW_assoc, xorW_comm c, ← xorW_assoc, xorW_comm (xorW a c) c, ← xorW_assoc]
  · rw [xorW_comm (xorW c a), xorW_self_left _ _ (by simp [length_xorW, h])]

theorem length_zerosW (m : ℕ) : (zerosW m).length = m := by simp [zerosW]

/-! ### Circuits: prefixes and consistency of the wire values -/

theorem foldl_estep_prefix : ∀ (gs : GateList) (s : List Bool × Bool),
    ∃ t, (gs.foldl estep s).1 = s.1 ++ t
  | [], s => ⟨[], by simp⟩
  | g :: gs, s => by
    obtain ⟨t, ht⟩ := foldl_estep_prefix gs (estep s g)
    exact ⟨(estep s g).2 :: t, by rw [List.foldl_cons, ht]; simp [estep]⟩

theorem getD_foldl_estep (gs : GateList) (s : List Bool × Bool) {w : ℕ} (hw : w < s.1.length) :
    (gs.foldl estep s).1.getD w true = s.1.getD w true := by
  obtain ⟨t, ht⟩ := foldl_estep_prefix gs s
  rw [ht]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

/-- The value of an input wire `w ≤ n` is `(1, x)_w`. -/
theorem val_input (f : Circuit) (x : List Bool) {w : ℕ} (hw : w < x.length + 1) :
    val f x w = (true :: x).getD w true :=
  getD_foldl_estep f.gates (true :: x, true) (by simpa using hw)

/-- `v` is consistent with the gates `gs` from gate `j` on: the output wire of each gate carries
the NAND of the (normalized) wires it reads. -/
def Consistent (n : ℕ) (v : ℕ → Bool) (j : ℕ) (gs : GateList) : Prop :=
  ∀ k (hk : k < gs.length), v (n + 1 + (j + k)) =
    !(v (rd n (j + k) gs[k].1) && v (rd n (j + k) gs[k].2))

theorem consistent_foldl (n : ℕ) : ∀ (gs : GateList) (j : ℕ) (ws : List Bool) (c : Bool),
    ws.length = n + 1 + j → ws.getD 0 true = true →
      Consistent n (fun w => (gs.foldl estep (ws, c)).1.getD w true) j gs
  | [], _, _, _, _, _ => fun k hk => by simp at hk
  | g :: gs, j, ws, c, hws, h0 => by
    intro k hk
    have hws' : (estep (ws, c) g).1 = ws ++ [!(ws.getD g.1 true && ws.getD g.2 true)] := rfl
    have hrd : ∀ i, ws.getD (rd n j i) true = ws.getD i true := by
      intro i
      unfold rd
      split_ifs with h
      · rfl
      · rw [h0]
        simp [List.getD_eq_getElem?_getD, hws, show ¬ i < n + 1 + j from h]
    have hl : (estep (ws, c) g).1.length = n + 1 + j + 1 := by rw [hws']; simp [hws]
    have hA := rd_lt n j g.1
    have hB := rd_lt n j g.2
    rcases k with _ | k
    · have e : ∀ w, w < n + 1 + j + 1 → (gs.foldl estep (estep (ws, c) g)).1.getD w true =
          (ws ++ [!(ws.getD g.1 true && ws.getD g.2 true)]).getD w true := fun w hw => by
        rw [getD_foldl_estep gs _ (by rw [hl]; exact hw), hws']
      show (gs.foldl estep (estep (ws, c) g)).1.getD (n + 1 + (j + 0)) true =
        !((gs.foldl estep (estep (ws, c) g)).1.getD (rd n (j + 0) g.1) true &&
          (gs.foldl estep (estep (ws, c) g)).1.getD (rd n (j + 0) g.2) true)
      simp only [Nat.add_zero]
      rw [e (n + 1 + j) (by omega), e (rd n j g.1) (by omega), e (rd n j g.2) (by omega),
        List.getD_append_right _ _ _ (n + 1 + j) (by omega),
        List.getD_append _ _ _ (rd n j g.1) (by omega), List.getD_append _ _ _ (rd n j g.2) (by omega),
        hrd, hrd, hws, Nat.sub_self]
      rfl
    · have := consistent_foldl n gs (j + 1) (estep (ws, c) g).1 (estep (ws, c) g).2
        (by rw [hws']; simp [hws]; omega)
        (by
          rw [hws']
          rcases ws with _ | ⟨y, ws⟩
          · simp at hws; omega
          · simpa using h0) k (by simpa using hk)
      simp only [List.foldl_cons, List.getElem_cons_succ]
      rw [show j + (k + 1) = j + 1 + k by omega]
      exact this

/-- The wire values of a circuit are consistent with its gates. -/
theorem consistent_val (f : Circuit) (x : List Bool) :
    Consistent x.length (val f x) 0 f.gates :=
  consistent_foldl x.length f.gates 0 (true :: x) true (by simp) rfl

/-! ### The hybrids -/

/-- Random functions `{0,1}^{ι+3} → {0,1}^{κ+1}` (`Funs[X, Y]` of the PRF). -/
abbrev Fn (ι κ : ℕ) : Type := PRF.Funs (ι + 3) (κ + 1)

/-- A random function as a word function. -/
def rfW {ι κ : ℕ} (R : Fn ι κ) (z : List Bool) : List Bool :=
  PRF.funWord (R (PRF.wordFun (ι + 3) z))

theorem length_rfW {ι κ : ℕ} (R : Fn ι κ) (z : List Bool) : (rfW R z).length = κ + 1 :=
  PRF.funWord_length _

/-- The randomness of the hybrids: that of `Garble` and one random function per wire. -/
abbrev HR (p : Params) (ι κ : ℕ) : Type := Rand p κ × (Fin (nW p) → Fn ι κ)

/-- The random function of wire `w`. -/
def rfOf {p : Params} {ι κ : ℕ} (σ : HR p ι κ) (w : ℕ) : Fn ι κ :=
  if h : w < nW p then σ.2 ⟨w, h⟩ else fun _ _ => false

/-- The key of value `u` on wire `w` is *ideal* in hybrid `i`: it is inactive (`u ≠ v_w`) and
`w < i`. -/
def idl (v : ℕ → Bool) (i w : ℕ) (u : Bool) : Bool := decide (u ≠ v w ∧ w < i)

/-- The masks of hybrid `i`: random functions under the ideal keys, the PRF elsewhere. -/
def maskH {p : Params} {ι κ : ℕ} (F : List Bool → List Bool → List Bool) (v : ℕ → Bool) (i : ℕ)
    (σ : HR p ι κ) : ℕ → Bool → List Bool → List Bool := fun w u z =>
  if idl v i w u then rfW (rfOf σ w) z else F (kOf σ.1 w u) z

/-- The answer `(F, X)` built from tables with the given masks and flags; `X` is the tokens of the
values `v_0, …, v_n` of the wires `0..n`. -/
def viewW (p : Params) (ι : ℕ) (f : Circuit) (v : ℕ → Bool) (r : ℕ → Bool)
    (L : ℕ → Bool → List Bool) (mask : ℕ → Bool → List Bool → List Bool)
    (drop : ℕ → Bool → Bool) : List Bool :=
  encodeTuple [garbledF f (tables ι p.inputs r mask (tokOf r L) drop 0 f.gates),
    encodeTuple ((List.range (p.inputs + 1)).map fun w => tokOf r L w (v w))]

/-- The answer of hybrid `i` on the randomness `σ`. -/
def hybView (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool) (f : Circuit)
    (v : ℕ → Bool) (i : ℕ) (σ : HR p ι κ) : List Bool :=
  viewW p ι f v (rOf σ.1) (kOf σ.1) (maskH F v i σ) (idl v i)

/-- **Hybrid `i`**: the law of its answer. -/
noncomputable def hyb (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (v : ℕ → Bool) (i : ℕ) : PMF (List Bool) :=
  (unif (HR p ι κ)).map (hybView p ι κ F f v i)

/-- The masks of hybrid `i` with the mask under the inactive key of wire `i` replaced by `h`. -/
def maskS {p : Params} {ι κ : ℕ} (F : List Bool → List Bool → List Bool) (v : ℕ → Bool) (i : ℕ)
    (h : List Bool → List Bool) (σ : HR p ι κ) : ℕ → Bool → List Bool → List Bool := fun w u z =>
  if w = i ∧ u = !v i then h z else maskH F v i σ w u z

/-- The answer of the PRF adversary of step `i` with the oracle function `h`. -/
def stepView (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool) (f : Circuit)
    (v : ℕ → Bool) (i : ℕ) (h : List Bool → List Bool) (σ : HR p ι κ) : List Bool :=
  viewW p ι f v (rOf σ.1) (kOf σ.1) (maskS F v i h σ) (idl v i)

/-- **The answer law of step `i`** with the oracle function `h`. -/
noncomputable def stepAns (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (v : ℕ → Bool) (i : ℕ) (h : List Bool → List Bool) : PMF (List Bool) :=
  (unif (HR p ι κ)).map (stepView p ι κ F f v i h)

/-- **The real answer** of the challenger of Attack Game 23.1 on `(f, x)`: `(F, Encode(e, x))`. -/
noncomputable def realAns (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (x : List Bool) : PMF (List Bool) :=
  (garbleLaw p ι κ F f).map fun g => encodeTuple [g.1, encodeFn p g.2.1 x]

/-! ### Hybrid `0` is the real game -/

theorem realAns_eq_hyb0 (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (x : List Bool) (hx : IsInput p x) :
    realAns p ι κ F f x = hyb p ι κ F f (val f x) 0 := by
  unfold realAns hyb garbleLaw
  rw [PMF.map_comp]
  have hxl : x.length = p.inputs := hx
  have : hybView p ι κ F f (val f x) 0 = fun σ =>
      ((fun g : Garbled => encodeTuple [g.1, encodeFn p g.2.1 x]) ∘ garbleFn p ι F f) σ.1 := by
    funext σ
    simp only [Function.comp_apply, garbleFn, hybView, viewW]
    rw [encodeFn_garble p _ x hx]
    have hm : maskH (p := p) F (val f x) 0 σ = fun w u z => F (kOf σ.1 w u) z := by
      funext w u z; simp [maskH, idl]
    have hd : idl (val f x) 0 = fun _ _ => false := by funext w u; simp [idl]
    rw [hm, hd]
    have hX : ((List.range (p.inputs + 1)).map fun w => tokOf (rOf σ.1) (kOf σ.1) w (val f x w)) =
        (List.range (true :: x).length).map fun w =>
          tokOf (rOf σ.1) (kOf σ.1) w ((true :: x).getD w true) := by
      simp only [List.length_cons, hxl]
      apply List.map_congr_left
      intro w hw
      rw [List.mem_range] at hw
      rw [val_input f x (by omega)]
    rw [hX]
  rw [this, unif_prod_map_fst]

/-! ### Congruence of tables -/

theorem tables_congr (ι n : ℕ) (r : ℕ → Bool) (m m' : ℕ → Bool → List Bool → List Bool)
    (P P' : ℕ → Bool → List Bool) (d d' : ℕ → Bool → Bool) :
    ∀ (gs : GateList) (j : ℕ), (∀ k (hk : k < gs.length) (a b : Bool),
        row ι n (j + k) gs[k] r m P d a b = row ι n (j + k) gs[k] r m' P' d' a b) →
      tables ι n r m P d j gs = tables ι n r m' P' d' j gs
  | [], _, _ => rfl
  | g :: gs, j, h => by
    simp only [tables, table]
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rw [h0, h0, h0, h0, tables_congr ι n r m m' P P' d d' gs (j + 1) (fun k hk a b => by
      have := h (k + 1) (by simpa using hk) a b
      rw [show j + (k + 1) = j + 1 + k by omega] at this
      simpa using this)]

/-- Rows agree if the masks agree and the plaintexts agree where they are used. -/
theorem row_congr_plain (ι n j : ℕ) (g : ℕ × ℕ) (r : ℕ → Bool)
    (m : ℕ → Bool → List Bool → List Bool) (P P' : ℕ → Bool → List Bool) (d : ℕ → Bool → Bool)
    (a b : Bool)
    (h : (d (rd n j g.1) (xor a (r (rd n j g.1))) || d (rd n j g.2) (xor b (r (rd n j g.2))))
        = false →
      P (n + 1 + j) (!(xor a (r (rd n j g.1)) && xor b (r (rd n j g.2)))) =
        P' (n + 1 + j) (!(xor a (r (rd n j g.1)) && xor b (r (rd n j g.2))))) :
    row ι n j g r m P d a b = row ι n j g r m P' d a b := by
  unfold row
  by_cases hd : (d (rd n j g.1) (xor a (r (rd n j g.1))) || d (rd n j g.2) (xor b (r (rd n j g.2))))
    = true
  · rw [if_pos hd, if_pos hd]
  · rw [if_neg hd, if_neg hd, h (by simpa using hd)]

/-! ### The inactive key of wire `i` is unused in step `i` -/

/-- Overwrite the key `L i u` of the randomness. -/
def setKey {p : Params} {ι κ : ℕ} (i : Fin (nW p)) (u : Bool) (σ : HR p ι κ) (y : Fin κ → Bool) :
    HR p ι κ :=
  ((σ.1.1, Function.update σ.1.2 i (Function.update (σ.1.2 i) u y)), σ.2)

theorem kOf_setKey {p : Params} {ι κ : ℕ} (i : Fin (nW p)) (u : Bool) (σ : HR p ι κ)
    (y : Fin κ → Bool) (w : ℕ) (u' : Bool) (hne : ¬ (w = i.val ∧ u' = u)) :
    kOf (setKey i u σ y).1 w u' = kOf σ.1 w u' := by
  unfold kOf setKey
  split_ifs with hw
  · congr 1
    dsimp only
    by_cases hwi : (⟨w, hw⟩ : Fin (nW p)) = i
    · rw [hwi, Function.update_self, Function.update_of_ne]
      intro hu; apply hne; exact ⟨congrArg Fin.val hwi, hu⟩
    · rw [Function.update_of_ne hwi]
  · rfl

/-- **The inactive key of wire `i` is not used by the answer of step `i`** (given a consistent `v`,
`i` a wire): changing it changes nothing. -/
theorem stepView_indep (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (v : ℕ → Bool) (hv : Consistent p.inputs v 0 f.gates)
    (i : Fin (nW p)) (h : List Bool → List Bool) (σ : HR p ι κ) (y : Fin κ → Bool) :
    stepView p ι κ F f v i h (setKey i (!v i) σ y) = stepView p ι κ F f v i h σ := by
  have hr : rOf (setKey i (!v i) σ y).1 = rOf σ.1 := rfl
  have hrf : ∀ w, rfOf (setKey i (!v i) σ y) w = rfOf σ w := fun w => rfl
  have hm : maskS F v i h (setKey i (!v i) σ y) = maskS F v i h σ := by
    funext w u z
    unfold maskS maskH
    by_cases hwu : w = i.val ∧ u = !v i
    · rw [if_pos hwu, if_pos hwu]
    · rw [if_neg hwu, if_neg hwu, hrf, kOf_setKey i _ σ y w u hwu]
  unfold stepView viewW
  rw [hr, hm]
  have htab : tables ι p.inputs (rOf σ.1) (maskS F v i h σ)
      (tokOf (rOf σ.1) (kOf (setKey i (!v i) σ y).1)) (idl v i) 0 f.gates =
      tables ι p.inputs (rOf σ.1) (maskS F v i h σ) (tokOf (rOf σ.1) (kOf σ.1)) (idl v i) 0
        f.gates := by
    apply tables_congr
    intro k hk a b
    apply row_congr_plain
    intro hd
    simp only [Nat.zero_add] at hd ⊢
    simp only [Bool.or_eq_false_iff] at hd
    unfold tokOf
    rw [kOf_setKey]
    rintro ⟨hC, hu⟩
    have hA := rd_lt p.inputs k f.gates[k].1
    have hB := rd_lt p.inputs k f.gates[k].2
    have hcons := hv k hk
    simp only [Nat.zero_add] at hcons
    have hA' : xor a (rOf σ.1 (rd p.inputs k f.gates[k].1)) = v (rd p.inputs k f.gates[k].1) := by
      have := hd.1
      unfold idl at this
      simp only [decide_eq_false_iff_not, not_and, not_lt] at this
      by_contra hne
      have := this hne
      omega
    have hB' : xor b (rOf σ.1 (rd p.inputs k f.gates[k].2)) = v (rd p.inputs k f.gates[k].2) := by
      have := hd.2
      unfold idl at this
      simp only [decide_eq_false_iff_not, not_and, not_lt] at this
      by_contra hne
      have := this hne
      omega
    rw [hA', hB', ← hcons, hC] at hu
    cases hvi : v i.val <;> simp [hvi] at hu
  have hX : ((List.range (p.inputs + 1)).map fun w =>
      tokOf (rOf σ.1) (kOf (setKey i (!v i) σ y).1) w (v w)) =
      (List.range (p.inputs + 1)).map fun w => tokOf (rOf σ.1) (kOf σ.1) w (v w) := by
    apply List.map_congr_left
    intro w _
    unfold tokOf
    rw [kOf_setKey]
    rintro ⟨hw, hu⟩
    rw [hw] at hu
    cases hvi : v i.val <;> simp [hvi] at hu
  rw [htab, hX]

/-! ### Step `i`, real side: hybrid `i` -/

/-- **Step `i` with the PRF under a fresh uniform key is hybrid `i`.** -/
theorem stepAns_real (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (v : ℕ → Bool) (hv : Consistent p.inputs v 0 f.gates) (i : Fin (nW p)) :
    ((uniformWord κ).bind fun k => stepAns p ι κ F f v i (F k)) = hyb p ι κ F f v i := by
  have hu : uniformWord κ = (unif (Fin κ → Bool)).map List.ofFn := rfl
  rw [hu, PMF.bind_map]
  unfold stepAns hyb
  refine (unif_resample (fun σ : HR p ι κ => σ.1.2 i (!v i)) (setKey i (!v i))
    (fun σ y => by simp [setKey]) (fun σ => by simp [setKey])
    (fun σ x y => by simp [setKey]) (fun σ y => stepView p ι κ F f v i (F (List.ofFn y)) σ)
    (fun σ x y => stepView_indep p ι κ F f v hv i _ σ y)).trans ?_
  congr 1
  funext σ
  unfold stepView hybView
  congr 1
  funext w u z
  unfold maskS maskH
  by_cases hwu : w = i.val ∧ u = !v i
  · rw [if_pos hwu]
    have hid : idl v i w u = false := by simp [idl, hwu.1]
    rw [hid]
    obtain ⟨rfl, rfl⟩ := hwu
    simp [kOf, i.isLt]
  · rw [if_neg hwu]

/-! ### Step `i`, ideal side: the random function of wire `i` -/

/-- **Step `i` with a uniform random function** is the law where the random function `R_i` of
the hybrid randomness masks under the inactive key of wire `i`. -/
theorem stepAns_ideal_resample (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (v : ℕ → Bool) (i : Fin (nW p)) :
    ((unif (Fn ι κ)).bind fun R => stepAns p ι κ F f v i (rfW R)) =
      (unif (HR p ι κ)).map fun σ => stepView p ι κ F f v i (rfW (σ.2 i)) σ := by
  unfold stepAns
  refine unif_resample (fun σ : HR p ι κ => σ.2 i) (fun σ y => (σ.1, Function.update σ.2 i y))
    (fun σ y => by simp) (fun σ => by simp) (fun σ x y => by simp)
    (fun σ R => stepView p ι κ F f v i (rfW R) σ) (fun σ x y => ?_)
  unfold stepView
  congr 1
  funext w u z
  unfold maskS maskH
  by_cases hwu : w = i.val ∧ u = !v i
  · rw [if_pos hwu, if_pos hwu]
  · rw [if_neg hwu, if_neg hwu]
    by_cases hid : idl v i w u = true
    · rw [if_pos hid, if_pos hid]
      have hw : w < i.val := by simp [idl] at hid; exact hid.2
      unfold rfOf
      split_ifs with h
      · simp only
        rw [Function.update_of_ne]
        intro he; rw [← he] at hw; simp at hw
      · rfl
    · rw [if_neg hid, if_neg hid]

end Foundations.Yao
