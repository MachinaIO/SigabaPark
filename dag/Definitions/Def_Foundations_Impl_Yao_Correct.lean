import Definitions.Def_Foundations_Impl_Yao

/-!
# Yao's garbled circuits: correctness and output simulatability

For the construction of `Def_Foundations_Impl_Yao` (Boneh–Shoup Section 23.3.4):

* `evalRec_honest`: gate by gate, `GateEval` on the tokens of the wire values returns the token of
  the gate's output value (the computation after (23.15), p. 1026);
* `evalFn_garble`: `Eval(F, Encode(e, x))` is the tuple of the tokens `X_o⁽ᶠᵒ⁽ˣ⁾⁾` of the output
  wires, for every circuit, every randomness of `Garble` and every input;
* `correct`: an implementation with the laws `Laws` is correct (Definition 23.1);
* `outputSimulatable`: and output simulatable (Definition 23.4), `Reverse` picking tokens from the
  decoding data as `Encode` does from the encoding data (as the book observes, p. 1028).

Both need only that the PRF function `F` maps keys of `κ` bits and inputs of `ι + 3` bits to words of
`κ + 1` bits (`FLen`), i.e. PRF well-formedness with `outLen = κ + 1`.
-/

namespace Foundations.Yao

open SigabaNeo Garbling Cslib

/-! ### Decoding what was encoded -/

theorem decodeArgs_encodeTuple (xs : List (List Bool)) :
    decodeArgs xs.length (encodeTuple xs) = some xs := by
  have h : ∃ ys : List (List Bool), ys.length = xs.length ∧ encodeTuple ys = encodeTuple xs :=
    ⟨xs, rfl, rfl⟩
  unfold decodeArgs
  rw [dite_eq_left h]
  exact congrArg some (encodeTuple_injective (Classical.choose_spec h).2)

theorem decodeArgs_encodeTuple' {n : ℕ} (xs : List (List Bool)) (h : xs.length = n) :
    decodeArgs n (encodeTuple xs) = some xs := by
  subst h; exact decodeArgs_encodeTuple xs

theorem decodeBy_apply {α : Type} (e : α ↪ List Bool) (a : α) : decodeBy e (e a) = some a := by
  have h : ∃ b, e b = e a := ⟨a, rfl⟩
  unfold decodeBy
  rw [dite_eq_left h]
  exact congrArg some (e.injective (Classical.choose_spec h))

theorem pick_pairW (T : ℕ → Bool → List Bool) (w : ℕ) (u : Bool) : pick (pairW T w) u = T w u := by
  unfold pick pairW
  rw [decodeArgs_encodeTuple' (n := 2) [T w false, T w true] rfl]
  cases u <;> rfl

theorem zipWith_pick_map (T : ℕ → Bool → List Bool) :
    ∀ (os : List ℕ) (ys : List Bool), os.length = ys.length →
      List.zipWith pick (os.map (pairW T)) ys = List.zipWith (fun o y => T o y) os ys
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | o :: os, y :: ys, h => by
    simp only [List.map_cons, List.zipWith_cons_cons, pick_pairW, List.cons.injEq, true_and]
    exact zipWith_pick_map T os ys (by simpa using h)

theorem zipWith_range (T : ℕ → Bool → List Bool) (ys : List Bool) :
    List.zipWith (fun o y => T o y) (List.range ys.length) ys =
      (List.range ys.length).map fun w => T w (ys.getD w true) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.length_zipWith, List.length_range, min_self] at h₁
  simp [List.getD_eq_getElem?_getD, h₁]

theorem rowIdx (r0 r1 r2 r3 : List Bool) (a b : Bool) :
    ((decodeArgs 4 (encodeTuple [r0, r1, r2, r3])).getD []).getD (2 * a.toNat + b.toNat) [] =
      if a then (if b then r3 else r2) else (if b then r1 else r0) := by
  rw [decodeArgs_encodeTuple' (n := 4) [r0, r1, r2, r3] rfl]
  cases a <;> cases b <;> rfl

/-! ### Honest evaluation -/

/-- `F` maps keys of `κ` bits and inputs of `ι + 3` bits to `κ + 1` bits. -/
def FLen (ι κ : ℕ) (F : List Bool → List Bool → List Bool) : Prop :=
  ∀ k z : List Bool, k.length = κ → z.length = ι + 3 → (F k z).length = κ + 1

theorem length_tables (ι n : ℕ) (r : ℕ → Bool) (mask : ℕ → Bool → List Bool → List Bool)
    (plain : ℕ → Bool → List Bool) (drop : ℕ → Bool → Bool) :
    ∀ (j : ℕ) (gs : GateList), (tables ι n r mask plain drop j gs).length = gs.length
  | _, [] => rfl
  | j, _ :: gs => by simp [tables, length_tables ι n r mask plain drop (j + 1) gs]

theorem length_foldl_estep : ∀ (gs : GateList) (s : List Bool × Bool),
    (gs.foldl estep s).1.length = s.1.length + gs.length
  | [], _ => rfl
  | g :: gs, s => by
    rw [List.foldl_cons, length_foldl_estep gs]
    simp [estep]; omega

section Honest

variable (ι n κ : ℕ) (F : List Bool → List Bool → List Bool) (r : ℕ → Bool)
  (L : ℕ → Bool → List Bool)

/-- The tokens of the values `ws` of the first wires. -/
def toksOf (ws : List Bool) : List (List Bool) :=
  (List.range ws.length).map fun w => tokOf r L w (ws.getD w true)

theorem getD_toksOf (ws : List Bool) {w : ℕ} (hw : w < ws.length) :
    (toksOf r L ws).getD w [] = tokOf r L w (ws.getD w true) := by
  simp [toksOf, List.getD_eq_getElem?_getD, hw]

/-- **`GateEval` is correct**: on the tokens of the wire values `ws` (the first `n + 1 + j`
wires), gate `j` outputs the token of its NAND value. -/
theorem gateOut_honest (hF : FLen ι κ F) (j : ℕ) (g : ℕ × ℕ) (ws : List Bool)
    (hws : ws.length = n + 1 + j) (h0 : ws.getD 0 true = true)
    (hL : ∀ w u, w < n + 1 + j + 1 → (L w u).length = κ) :
    gateOut ι n κ F j g (table ι n j g r (fun w u z => F (L w u) z) (tokOf r L) (fun _ _ => false))
        (toksOf r L ws) =
      tokOf r L (n + 1 + j) (!(ws.getD g.1 true && ws.getD g.2 true)) := by
  have hA := rd_lt n j g.1
  have hB := rd_lt n j g.2
  have hrd : ∀ i, ws.getD (rd n j i) true = ws.getD i true := by
    intro i
    unfold rd
    split_ifs with h
    · rfl
    · rw [h0]
      simp [List.getD_eq_getElem?_getD, hws, show ¬ i < n + 1 + j from h]
  rw [← hrd g.1, ← hrd g.2]
  set A := rd n j g.1
  set B := rd n j g.2
  set uA := ws.getD A true
  set uB := ws.getD B true
  have htA : (toksOf r L ws).getD A [] = tokOf r L A uA := getD_toksOf r L ws (by omega)
  have htB : (toksOf r L ws).getD B [] = tokOf r L B uB := getD_toksOf r L ws (by omega)
  have hLA : (L A uA).length = κ := hL A uA (by omega)
  have hLB : (L B uB).length = κ := hL B uB (by omega)
  unfold gateOut table
  rw [htA, htB, rowIdx]
  have e1 : (tokOf r L A uA).tail = L A uA := rfl
  have e2 : (tokOf r L A uA).headD false = xor uA (r A) := rfl
  have e3 : (tokOf r L B uB).tail = L B uB := rfl
  have e4 : (tokOf r L B uB).headD false = xor uB (r B) := rfl
  rw [e1, e2, e3, e4, if_pos hLA, if_pos hLB]
  have hrow : ∀ a b : Bool, a = xor uA (r A) → b = xor uB (r B) →
      row ι n j g r (fun w u z => F (L w u) z) (tokOf r L) (fun _ _ => false) a b =
        xorW (xorW (F (L A uA) (pt ι j a b false)) (F (L B uB) (pt ι j a b true)))
          (tokOf r L (n + 1 + j) (!(uA && uB))) := by
    intro a b ha hb
    subst ha hb
    unfold row
    rw [show rd n j g.1 = A from rfl, show rd n j g.2 = B from rfl]
    simp only [Bool.or_false, Bool.false_eq_true, ite_false, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false]
  have hsel : (if xor uA (r A) then (if xor uB (r B) then
      row ι n j g r (fun w u z => F (L w u) z) (tokOf r L) (fun _ _ => false) true true
      else row ι n j g r (fun w u z => F (L w u) z) (tokOf r L) (fun _ _ => false) true false)
      else (if xor uB (r B) then
      row ι n j g r (fun w u z => F (L w u) z) (tokOf r L) (fun _ _ => false) false true
      else row ι n j g r (fun w u z => F (L w u) z) (tokOf r L) (fun _ _ => false) false false)) =
      row ι n j g r (fun w u z => F (L w u) z) (tokOf r L) (fun _ _ => false)
        (xor uA (r A)) (xor uB (r B)) := by
    cases xor uA (r A) <;> cases xor uB (r B) <;> rfl
  rw [hsel, hrow _ _ rfl rfl]
  apply xorW_self_left
  rw [length_xorW, hF _ _ hLA (length_pt _ _ _ _ _), hF _ _ hLB (length_pt _ _ _ _ _)]
  simp only [min_self, tokOf, List.length_cons]
  rw [hL _ _ (by omega)]

/-- **Honest evaluation, gate by gate**: from the tokens of the values `ws` of the first
`n + 1 + j` wires, evaluating the gates `gs` (the first being gate `j`) on their honest tables
yields the tokens of all the wire values. -/
theorem evalRec_honest (hF : FLen ι κ F) :
    ∀ (gs : GateList) (j : ℕ) (ws : List Bool) (c : Bool), ws.length = n + 1 + j →
      ws.getD 0 true = true → (∀ w u, w < n + 1 + j + gs.length → (L w u).length = κ) →
      evalRec ι n κ F gs (tables ι n r (fun w u z => F (L w u) z) (tokOf r L) (fun _ _ => false) j gs)
        j (toksOf r L ws) = toksOf r L (gs.foldl estep (ws, c)).1
  | [], _, _, _, _, _, _ => rfl
  | g :: gs, j, ws, c, hws, h0, hL => by
    simp only [tables, evalRec, List.foldl_cons]
    rw [gateOut_honest ι n κ F r L hF j g ws hws h0 (fun w u hw => hL w u (by simp; omega))]
    have hws' : (estep (ws, c) g).1 = ws ++ [!(ws.getD g.1 true && ws.getD g.2 true)] := rfl
    have ht : toksOf r L ws ++ [tokOf r L (n + 1 + j) (!(ws.getD g.1 true && ws.getD g.2 true))] =
        toksOf r L (estep (ws, c) g).1 := by
      rw [hws']
      unfold toksOf
      rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
      congr 1
      · apply List.map_congr_left
        intro w hw
        rw [List.mem_range] at hw
        simp [List.getD_eq_getElem?_getD, hw, List.getElem?_append_left hw]
      · simp [hws, List.getD_eq_getElem?_getD]
    rw [ht]
    exact evalRec_honest hF gs (j + 1) _ _ (by rw [hws']; simp [hws]; omega)
      (by
        rw [hws']
        rcases ws with _ | ⟨x, ws⟩
        · simp at hws; omega
        · simpa using h0)
      (fun w u hw => hL w u (by simp; omega))

end Honest

/-! ### `Eval(F, Encode(e, x))` -/

/-- The wire values `v_w(x)` of a circuit. -/
def val (f : Circuit) (x : List Bool) (w : ℕ) : Bool := (f.wires x).getD w true

theorem length_wires (f : Circuit) (x : List Bool) :
    (f.wires x).length = x.length + 1 + f.gates.length := by
  unfold Circuit.wires
  rw [length_foldl_estep]
  simp

/-- `Encode(e, x)` on honest encoding data: the tokens of the wires `0..n` for `1, x`. -/
theorem encodeFn_garble (p : Params) (T : ℕ → Bool → List Bool) (x : List Bool)
    (hx : IsInput p x) :
    encodeFn p (encodeTuple ((List.range (p.inputs + 1)).map (pairW T))) x =
      encodeTuple ((List.range (true :: x).length).map fun w => T w ((true :: x).getD w true)) := by
  unfold encodeFn
  rw [decodeArgs_encodeTuple' _ (by simp), Option.getD_some,
    zipWith_pick_map T _ _ (by simp only [IsInput] at hx; simp [hx])]
  have : p.inputs + 1 = (true :: x).length := by simp [IsInput] at hx; simp [hx]
  rw [this, zipWith_range]

/-- **Honest evaluation**: `Eval(F, Encode(e, x))` is the tuple of the tokens `X_o⁽ᵛᵒ⁽ˣ⁾⁾` of the
output wires, for every circuit `f` of the shape, every randomness and every input. -/
theorem evalFn_garble (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (hF : FLen ι κ F) (f : Circuit) (hf : IsCircuit p f) (ρ : Rand p κ) (x : List Bool)
    (hx : IsInput p x) :
    evalFn p ι κ F (garbleFn p ι F f ρ).1 (encodeFn p (garbleFn p ι F f ρ).2.1 x) =
      encodeTuple (f.outs.map fun o => tokOf (rOf ρ) (kOf ρ) o (val f x o)) := by
  simp only [garbleFn]
  rw [encodeFn_garble p _ x hx]
  unfold evalFn garbledF
  rw [decodeArgs_encodeTuple' (n := 2) _ rfl]
  simp only [Option.getD_some, List.getD_cons_zero, List.getD_cons_succ]
  rw [decodeBy_apply]
  simp only
  rw [decodeArgs_encodeTuple' _ (by rw [length_tables, hf.1]), Option.getD_some,
    decodeArgs_encodeTuple' _ (by simpa [IsInput] using hx),
    Option.getD_some]
  have hxl : x.length = p.inputs := hx
  have key := evalRec_honest ι p.inputs κ F (rOf ρ) (kOf ρ) hF f.gates 0 (true :: x) true
    (by simp [hxl]) rfl (fun w u hw => length_kOf ρ (by rw [hf.1] at hw; simpa using hw) u)
  have e1 : ((List.range (true :: x).length).map fun w =>
      tokOf (rOf ρ) (kOf ρ) w ((true :: x).getD w true)) = toksOf (rOf ρ) (kOf ρ) (true :: x) := rfl
  rw [e1, key]
  congr 1
  apply List.map_congr_left
  intro o ho
  have hlen := length_wires f x
  have hol : o < (f.wires x).length := by
    rw [hlen, hxl, hf.1]; exact hf.2.2.2 o ho
  exact getD_toksOf _ _ _ hol

/-! ### Decoding -/

theorem tokOf_ne (r : ℕ → Bool) (L : ℕ → Bool → List Bool) (w : ℕ) :
    tokOf r L w false ≠ tokOf r L w true := by
  intro h
  have := congrArg List.head? h
  cases hr : r w <;> simp [tokOf, hr] at this

theorem decAll_honest (T : ℕ → Bool → List Bool) (hT : ∀ w, T w false ≠ T w true)
    (v : ℕ → Bool) : ∀ os : List ℕ,
      decAll (os.map (pairW T)) (os.map fun o => T o (v o)) = some (os.map v)
  | [] => rfl
  | o :: os => by
    simp only [List.map_cons, decAll, decAll_honest T hT v os]
    have : decBit (pairW T o) (T o (v o)) = some (v o) := by
      unfold decBit
      rw [pick_pairW, pick_pairW]
      cases hv : v o
      · simp
      · simp [Ne.symm (hT o)]
    rw [this]

/-! ### Correctness and output simulatability -/

variable {p : Params} {ι κ : ℕ} {F : List Bool → List Bool → List Bool} {impl : Impl sig}

theorem evalLaw_garble (hl : Laws p ι κ F impl) (g : Garbled) (x : List Bool) :
    evalLaw p impl g x = PMF.pure (evalFn p ι κ F g.1 (encodeFn p g.2.1 x)) := by
  unfold evalLaw
  rw [hl.encode, PMF.pure_bind, hl.eval]

/-- **Correctness** (Definition 23.1). -/
theorem correct (hl : Laws p ι κ F impl) (hF : FLen ι κ F) : Correct p impl := by
  intro f hf g hg x hx Y hY y hy
  rw [hl.garble f hf, garbleLaw, PMF.support_map] at hg
  obtain ⟨ρ, -, rfl⟩ := hg
  rw [evalLaw_garble hl, PMF.support_pure, Set.mem_singleton_iff, evalFn_garble p ι κ F hF f hf ρ x hx]
    at hY
  rw [hl.decode, PMF.support_pure, Set.mem_singleton_iff, hY] at hy
  rw [hy]
  unfold decodeFn
  rw [decodeArgs_encodeTuple' _ (by simp [hf.2.2.1])]
  simp only [garbleFn]
  rw [decodeArgs_encodeTuple' _ (by simp [hf.2.2.1]), Option.getD_some,
    decAll_honest _ (tokOf_ne _ _) (val f x)]
  rfl

/-- **Output simulatability** (Definition 23.4), with `Reverse = reverseFn`. -/
theorem outputSimulatable (hl : Laws p ι κ F impl) (hF : FLen ι κ F) : OutputSimulatable p impl := by
  intro f hf g hg x hx Y hY Y' hY'
  rw [hl.garble f hf, garbleLaw, PMF.support_map] at hg
  obtain ⟨ρ, -, rfl⟩ := hg
  rw [evalLaw_garble hl, PMF.support_pure, Set.mem_singleton_iff, evalFn_garble p ι κ F hF f hf ρ x hx]
    at hY
  rw [hl.reverse, PMF.support_pure, Set.mem_singleton_iff] at hY'
  rw [hY, hY']
  unfold reverseFn
  simp only [garbleFn]
  rw [decodeArgs_encodeTuple' _ (by simp [hf.2.2.1]), Option.getD_some,
    zipWith_pick_map _ _ _ (by simp [Circuit.eval])]
  congr 1
  unfold Circuit.eval
  rw [List.zipWith_map_right]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [val]

end Foundations.Yao
