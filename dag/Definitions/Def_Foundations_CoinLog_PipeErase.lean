import Definitions.Def_Foundations_CoinLog_PipeBase

/-!
# Pipeline kit: the reset phase between the two passes (parallel erasure)

The machine `eTM k` acts on `k + 5` tapes laid out as in `Foundations.CoinLog.twoPass_pipeline`'s
machine: tapes `0, …, k - 1` are the work tapes of the source machine `N`, tape `k` the coin log,
tape `k + 1` the unary clock (`clkTape T`: cells `-T, …, 0`), tapes `k + 2, k + 3, k + 4` are not
touched. From the end of pass 1 it

1. rewinds the input head to cell `1` (states `0`, `1`);
2. rewinds the log head to cell `0` (states `2`, `3`);
3. moves all `k` heads of `N` **in parallel** left by `2 T + 5` cells (states `4`, `5`, `6`; the
   clock is the ruler, traversed once in each direction);
4. moves them right by `5 (T + 2)` cells writing blanks (states `7`–`11`, five traversals of the
   clock), so each head `i` erases `[p_i - 2 T - 5, p_i + 3 T + 5)`;
5. puts the clock head back on `1 - T` (state `12`).

`runs_eTM`: from the end of pass 1 (log `tapeOfList L` with head at `|L|`, clock head at `1`),
it runs exactly `(p - 1) + |L| + 7 T + 20` steps (`p` the input head) to the configuration with
the input head at `1`, the log head at `0`, the clock head at `1 - T`, and each tape `i < k`
erased on `[p_i - 2 T - 5, p_i + 3 T + 5)` with its head at `p_i + 3 T + 5`.
The time does not depend on `k`: the erasure is parallel.
-/

namespace Foundations
namespace Pipe

open SigabaNeo SigabaNeo.Compose Cslib Turing MultiTapeMachine

variable {k : ℕ} {x : List Bool}

/-- The log tape. -/
def iL (k : ℕ) : Fin (k + 5) := ⟨k, by omega⟩
/-- The clock. -/
def iC (k : ℕ) : Fin (k + 5) := ⟨k + 1, by omega⟩

/-- The tapes during the reset: those of `N` given by `NF`, the others by `F0`. -/
def eF (F0 : Fin (k + 5) → ℤ → Option Bool) (NF : Fin k → ℤ → Option Bool) :
    Fin (k + 5) → ℤ → Option Bool :=
  fun i => if h : i.val < k then NF ⟨i.val, h⟩ else F0 i

/-- The heads during the reset: those of `N`, the log head `lp`, the clock head `cp`. -/
def eP (P0 : Fin (k + 5) → ℤ) (NP : Fin k → ℤ) (lp cp : ℤ) : Fin (k + 5) → ℤ :=
  fun i => if h : i.val < k then NP ⟨i.val, h⟩ else if i.val = k then lp
    else if i.val = k + 1 then cp else P0 i

/-- A configuration of the reset. -/
def ec {S : Type} (F0 : Fin (k + 5) → ℤ → Option Bool) (P0 : Fin (k + 5) → ℤ) (q : Option S)
    (ip : Fin (x.length + 2)) (NF : Fin k → ℤ → Option Bool) (NP : Fin k → ℤ) (lp cp : ℤ)
    (out : List Bool) : Config (k + 5) Bool S (Fin 0) x :=
  bc q ip (eF F0 NF) (eP P0 NP lp cp) out

/-- The per-tape action of the reset. -/
def eW (nw : Option (Option Bool)) (nd ld cd : SignType) (i : Fin (k + 5)) :
    Option (Option Bool) × SignType :=
  if i.val < k then (nw, nd) else if i.val = k then (none, ld) else if i.val = k + 1 then (none, cd)
    else (none, 0)

/-- An action of the reset. -/
def eAct {S : Type} (di : SignType) (nw : Option (Option Bool)) (nd ld cd : SignType)
    (q : Option S) : Turing.Action (k + 5) Bool S :=
  ⟨di, eW nw nd ld cd, none, q⟩

theorem ec_step {S : Type} (F0 : Fin (k + 5) → ℤ → Option Bool) (P0 : Fin (k + 5) → ℤ)
    (q q' : Option S) (ip : Fin (x.length + 2)) (NF : Fin k → ℤ → Option Bool) (NP : Fin k → ℤ)
    (lp cp : ℤ) (out : List Bool) (di : SignType) (nw : Option (Option Bool)) (nd ld cd : SignType)
    (sym : Fin 0 → Option Bool) (mv : Fin 0 → SignType) :
    (ec F0 P0 q ip NF NP lp cp out).step (eAct di nw nd ld cd q') sym mv =
      ec F0 P0 q' (moveInputPos ip di) (fun i => upd (NF i) (NP i) nw) (fun i => NP i + nd)
        (lp + ld) (cp + cd) out := by
  unfold ec eAct
  rw [bc_step]
  simp only [Option.toList_none, List.append_nil]
  congr 1
  · funext i
    unfold eF eP eW
    by_cases h : i.val < k
    · simp [h]
    · simp only [h, dite_false, if_false]
      split_ifs <;> rfl
  · funext i
    unfold eP eW
    by_cases h : i.val < k
    · simp [h]
    · simp only [h, dite_false, if_false]
      split_ifs <;> simp

theorem ec_symL (F0 : Fin (k + 5) → ℤ → Option Bool) (P0 : Fin (k + 5) → ℤ)
    (NF : Fin k → ℤ → Option Bool) (NP : Fin k → ℤ) (lp cp : ℤ) :
    eF F0 NF (iL k) (eP P0 NP lp cp (iL k)) = F0 (iL k) lp := by
  simp [eF, eP, iL]

theorem ec_symC (F0 : Fin (k + 5) → ℤ → Option Bool) (P0 : Fin (k + 5) → ℤ)
    (NF : Fin k → ℤ → Option Bool) (NP : Fin k → ℤ) (lp cp : ℤ) :
    eF F0 NF (iC k) (eP P0 NP lp cp (iC k)) = F0 (iC k) cp := by
  simp [eF, eP, iC]

/-! ### The machine -/

/-- Erase (states `7`–`11`) or move left (states `5`, `6`). -/
def nwOf (q : Fin 13) : Option (Option Bool) := if 7 ≤ q.val then some none else none
/-- The move of the heads of `N` in a traversal state. -/
def ndOf (q : Fin 13) : SignType := if 7 ≤ q.val then 1 else -1
/-- The direction of the clock head in a traversal state. -/
def dOf (q : Fin 13) : SignType := if q.val % 2 = 1 then -1 else 1

/-- The transition of the reset in state `q`, reading the input symbol `a`, the log symbol `l`
and the clock symbol `c`. -/
def eStep (k : ℕ) (q : Fin 13) (a l c : Option Bool) : Turing.Action (k + 5) Bool (Fin 13) :=
  if q.val = 0 then eAct (-1) none 0 0 0 (some 1)
  else if q.val = 1 then
    (if a = none then eAct 1 none 0 0 0 (some 2) else eAct (-1) none 0 0 0 (some 1))
  else if q.val = 2 then eAct 0 none 0 (-1) 0 (some 3)
  else if q.val = 3 then
    (if l = none then eAct 0 none 0 1 0 (some 4) else eAct 0 none 0 (-1) 0 (some 3))
  else if q.val = 4 then eAct 0 none (-1) 0 (-1) (some 5)
  else if h : q.val ≤ 11 then
    (if c = some true then eAct 0 (nwOf q) (ndOf q) 0 (dOf q) (some q)
     else eAct 0 (nwOf q) (ndOf q) 0 (-dOf q) (some ⟨q.val + 1, by omega⟩))
  else eAct 0 none 0 0 1 none

/-- **The reset machine.** -/
def eTM (k : ℕ) : MultiTapePTM (k + 5) Bool (Fin 13) (Fin 0) where
  initial := 0
  tr q a w _ := fun _ => .step (eStep k q a (w (iL k)) (w (iC k))) Fin.elim0 Fin.elim0

section Runs

variable (F0 : Fin (k + 5) → ℤ → Option Bool) (P0 : Fin (k + 5) → ℤ) (out : List Bool)

theorem e_one (q : Fin 13) (ip : Fin (x.length + 2)) (NF : Fin k → ℤ → Option Bool)
    (NP : Fin k → ℤ) (lp cp : ℤ) :
    law (eTM k) 1 (ec F0 P0 (some q) ip NF NP lp cp out) =
      PMF.pure ((ec F0 P0 (some q) ip NF NP lp cp out).step
        (eStep k q (ec (S := Fin 13) F0 P0 (some q) ip NF NP lp cp out).tapes.inputSymbol
          (F0 (iL k) lp) (F0 (iC k) cp)) Fin.elim0 Fin.elim0) := by
  unfold ec
  rw [bc_one (eTM k) (fun q a w => eStep k q a (w (iL k)) (w (iC k))) (fun _ _ _ _ _ => rfl)]
  simp only [ec_symL, ec_symC]

/-- One live step of the reset, as a `Runs` prefix. -/
theorem e_cons {q : Fin 13} {ip : Fin (x.length + 2)} {NF : Fin k → ℤ → Option Bool}
    {NP : Fin k → ℤ} {lp cp : ℤ} {di : SignType} {nw : Option (Option Bool)} {nd ld cd : SignType}
    {q' : Option (Fin 13)} {t : ℕ} {f : Config (k + 5) Bool (Fin 13) (Fin 0) x}
    (hact : eStep k q (ec (S := Fin 13) F0 P0 (some q) ip NF NP lp cp out).tapes.inputSymbol
      (F0 (iL k) lp) (F0 (iC k) cp) = eAct di nw nd ld cd q')
    (h : Runs (eTM k) (ec F0 P0 q' (moveInputPos ip di) (fun i => upd (NF i) (NP i) nw)
      (fun i => NP i + nd) (lp + ld) (cp + cd) out) t f) :
    Runs (eTM k) (ec F0 P0 (some q) ip NF NP lp cp out) (t + 1) f := by
  refine runs_cons (by simp [ec]) ((e_one F0 P0 out _ _ _ _ _ _).trans ?_) h
  rw [hact, ec_step]

/-- The last step of the reset. -/
theorem e_halt {q : Fin 13} {ip : Fin (x.length + 2)} {NF : Fin k → ℤ → Option Bool}
    {NP : Fin k → ℤ} {lp cp : ℤ} {di : SignType} {nw : Option (Option Bool)} {nd ld cd : SignType}
    (hact : eStep k q (ec (S := Fin 13) F0 P0 (some q) ip NF NP lp cp out).tapes.inputSymbol
      (F0 (iL k) lp) (F0 (iC k) cp) = eAct di nw nd ld cd none) :
    Runs (eTM k) (ec F0 P0 (some q) ip NF NP lp cp out) 1
      (ec F0 P0 none (moveInputPos ip di) (fun i => upd (NF i) (NP i) nw)
        (fun i => NP i + nd) (lp + ld) (cp + cd) out) := by
  refine runs_halt (by simp [ec]) ((e_one F0 P0 out _ _ _ _ _ _).trans ?_) (by simp [ec])
  rw [hact, ec_step]

/-! ### The traversals -/

/-- The tapes of `N` after `j` steps of the traversal state `q`. -/
def NFm (q : Fin 13) (NF : Fin k → ℤ → Option Bool) (NP : Fin k → ℤ) (j : ℕ) :
    Fin k → ℤ → Option Bool :=
  fun i => if 7 ≤ q.val then eraseIv (NF i) (NP i) j else NF i

/-- The heads of `N` after `j` steps of the traversal state `q`. -/
def NPm (q : Fin 13) (NP : Fin k → ℤ) (j : ℕ) : Fin k → ℤ :=
  fun i => if 7 ≤ q.val then NP i + j else NP i - j

theorem NFm_succ (q : Fin 13) (NF : Fin k → ℤ → Option Bool) (NP : Fin k → ℤ) (j : ℕ) :
    (fun i => upd (NFm q NF NP j i) (NPm q NP j i) (nwOf q)) = NFm q NF NP (j + 1) := by
  funext i
  unfold NFm NPm nwOf
  by_cases h : 7 ≤ q.val
  · simp only [h, if_true]; exact eraseIv_succ _ _ _
  · simp only [h, if_false]; rfl

theorem NPm_succ (q : Fin 13) (NP : Fin k → ℤ) (j : ℕ) :
    (fun i => NPm q NP j i + (ndOf q : ℤ)) = NPm q NP (j + 1) := by
  funext i
  unfold NPm ndOf
  by_cases h : 7 ≤ q.val <;> simp [h] <;> ring

theorem NFm_zero (q : Fin 13) (NF : Fin k → ℤ → Option Bool) (NP : Fin k → ℤ) :
    NFm q NF NP 0 = NF := by
  funext i; unfold NFm; split_ifs <;> simp

theorem NPm_zero (q : Fin 13) (NP : Fin k → ℤ) : NPm q NP 0 = NP := by
  funext i; unfold NPm; split_ifs <;> simp

theorem eStep_trav_true (q : Fin 13) (h5 : 5 ≤ q.val) (h11 : q.val ≤ 11) (a l : Option Bool) :
    eStep k q a l (some true) = eAct 0 (nwOf q) (ndOf q) 0 (dOf q) (some q) := by
  unfold eStep
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), dif_pos h11, if_pos rfl]

theorem eStep_trav_end (q : Fin 13) (h5 : 5 ≤ q.val) (h11 : q.val ≤ 11) (a l c : Option Bool)
    (hc : c ≠ some true) :
    eStep k q a l c = eAct 0 (nwOf q) (ndOf q) 0 (-dOf q) (some ⟨q.val + 1, by omega⟩) := by
  unfold eStep
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), dif_pos h11, if_neg hc]

/-- **A traversal of the clock**: `T + 1` live cells then the blank one, applying the mode of `q`
to the heads of `N` at each of the `T + 2` steps. -/
theorem runs_trav (q : Fin 13) (h5 : 5 ≤ q.val) (h11 : q.val ≤ 11) (T : ℕ) (c₀ : ℤ)
    (hin : ∀ j : ℕ, j ≤ T → F0 (iC k) (c₀ + (dOf q : ℤ) * j) = some true)
    (hout : F0 (iC k) (c₀ + (dOf q : ℤ) * (T + 1 : ℕ)) = none)
    (ip : Fin (x.length + 2)) (NF : Fin k → ℤ → Option Bool) (NP : Fin k → ℤ) (lp : ℤ)
    {t : ℕ} {f : Config (k + 5) Bool (Fin 13) (Fin 0) x}
    (h : Runs (eTM k) (ec F0 P0 (some ⟨q.val + 1, by omega⟩) ip (NFm q NF NP (T + 2))
      (NPm q NP (T + 2)) lp (c₀ + (dOf q : ℤ) * T) out) t f) :
    Runs (eTM k) (ec F0 P0 (some q) ip NF NP lp c₀ out) (t + (T + 2)) f := by
  have key : ∀ m j : ℕ, j + m = T + 1 →
      Runs (eTM k) (ec F0 P0 (some q) ip (NFm q NF NP j) (NPm q NP j) lp
        (c₀ + (dOf q : ℤ) * j) out) (t + (m + 1)) f := by
    intro m
    induction m with
    | zero =>
      intro j hj
      obtain rfl : j = T + 1 := by omega
      refine e_cons F0 P0 out (eStep_trav_end q h5 h11 _ _ _ (by rw [hout]; simp)) ?_
      rw [NFm_succ, NPm_succ]
      convert h using 2
      · simp
      · simp only [SignType.coe_zero, add_zero]
      · simp only [SignType.coe_neg]; push_cast; ring
    | succ m ih =>
      intro j hj
      have hc := hin j (by omega)
      have hn := ih (j + 1) (by omega)
      have hr := e_cons F0 P0 out (ip := ip) (NF := NFm q NF NP j) (NP := NPm q NP j) (lp := lp)
        (cp := c₀ + (dOf q : ℤ) * j) (t := t + (m + 1)) (f := f)
        (by rw [hc]; exact eStep_trav_true q h5 h11 _ _) ?_
      · exact runs_of_eq hr (by omega)
      · rw [NFm_succ, NPm_succ]
        convert hn using 2
        · simp
        · simp only [SignType.coe_zero, add_zero]
        · push_cast; ring
  have := key (T + 1) 0 (by omega)
  rw [NFm_zero, NPm_zero] at this
  simpa using this

end Runs

section Whole

variable (F0 : Fin (k + 5) → ℤ → Option Bool) (P0 : Fin (k + 5) → ℤ) (out : List Bool)

/-- A step that leaves the tapes of `N` alone. -/
theorem e_consI {q : Fin 13} {ip : Fin (x.length + 2)} {NF : Fin k → ℤ → Option Bool}
    {NP : Fin k → ℤ} {lp cp : ℤ} {di : SignType} {ld cd : SignType}
    {q' : Option (Fin 13)} {t : ℕ} {f : Config (k + 5) Bool (Fin 13) (Fin 0) x}
    (hact : eStep k q (ec (S := Fin 13) F0 P0 (some q) ip NF NP lp cp out).tapes.inputSymbol
      (F0 (iL k) lp) (F0 (iC k) cp) = eAct di none 0 ld cd q')
    (h : Runs (eTM k) (ec F0 P0 q' (moveInputPos ip di) NF NP (lp + ld) (cp + cd) out) t f) :
    Runs (eTM k) (ec F0 P0 (some q) ip NF NP lp cp out) (t + 1) f := by
  refine e_cons F0 P0 out hact ?_
  have e2 : (fun i => NP i + ((0 : SignType) : ℤ)) = NP := by funext i; simp
  rw [e2]
  exact h

theorem eStep_in0 (a : Option Bool) (l c : Option Bool) :
    eStep k 0 a l c = eAct (-1) none 0 0 0 (some 1) := by
  unfold eStep; rfl

theorem eStep_in1_none (l c : Option Bool) :
    eStep k 1 none l c = eAct 1 none 0 0 0 (some 2) := by
  unfold eStep; simp

theorem eStep_in1_some (a : Bool) (l c : Option Bool) :
    eStep k 1 (some a) l c = eAct (-1) none 0 0 0 (some 1) := by
  unfold eStep; simp

theorem eStep_l2 (a l c : Option Bool) : eStep k 2 a l c = eAct 0 none 0 (-1) 0 (some 3) := by
  unfold eStep; simp

theorem eStep_l3_none (a c : Option Bool) : eStep k 3 a none c = eAct 0 none 0 1 0 (some 4) := by
  unfold eStep; simp

theorem eStep_l3_some (a : Option Bool) (b : Bool) (c : Option Bool) :
    eStep k 3 a (some b) c = eAct 0 none 0 (-1) 0 (some 3) := by
  unfold eStep; simp

theorem eStep_s4 (a l c : Option Bool) : eStep k 4 a l c = eAct 0 none (-1) 0 (-1) (some 5) := by
  unfold eStep; simp

theorem eStep_s12 (a l c : Option Bool) : eStep k 12 a l c = eAct 0 none 0 0 1 none := by
  unfold eStep; simp

/-- The input loop: from cell `p ≤ |x|` leftwards to cell `0`, then onto cell `1`. -/
theorem runs_inLoop (NF : Fin k → ℤ → Option Bool) (NP : Fin k → ℤ) (lp cp : ℤ) {t : ℕ}
    {f : Config (k + 5) Bool (Fin 13) (Fin 0) x}
    (h : Runs (eTM k) (ec F0 P0 (some 2) ⟨1, by omega⟩ NF NP lp cp out) t f) :
    ∀ p (ip : Fin (x.length + 2)), ip.val = p → p ≤ x.length →
      Runs (eTM k) (ec F0 P0 (some 1) ip NF NP lp cp out) (t + (p + 1)) f := by
  intro p
  induction p with
  | zero =>
    intro ip hip _
    have hs : (ec (S := Fin 13) F0 P0 (some 1) ip NF NP lp cp out).tapes.inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inl hip)
    refine e_consI F0 P0 out (by rw [hs]; exact eStep_in1_none _ _) ?_
    have hm : moveInputPos ip 1 = ⟨1, by omega⟩ := by
      apply Fin.ext
      have := val_moveInputPos_eq ip 1
      simp only [SignType.coe_one] at this
      show _ = 1
      omega
    rw [hm]
    simpa using h
  | succ p ih =>
    intro ip hip hp
    have hs : (ec (S := Fin 13) F0 P0 (some 1) ip NF NP lp cp out).tapes.inputSymbol =
        some x[p] := inputSymbolInner p (by simp [ec, bc]; omega) (by omega)
    have hm : (moveInputPos ip (-1)).val = p := by
      have := val_moveInputPos_eq ip (-1)
      simp only [SignType.coe_neg, SignType.coe_one] at this
      omega
    have hn := ih _ hm (by omega)
    have hr := e_consI F0 P0 out (t := t + (p + 1)) (f := f) (by rw [hs]; exact eStep_in1_some _ _ _)
      (by simpa using hn)
    exact runs_of_eq hr (by omega)

/-- The log loop: from cell `n - 1` leftwards to cell `-1`, then onto cell `0`. -/
theorem runs_logLoop (L : List Bool) (hL : F0 (iL k) = tapeOfList L) (ip : Fin (x.length + 2))
    (NF : Fin k → ℤ → Option Bool) (NP : Fin k → ℤ) (cp : ℤ) {t : ℕ}
    {f : Config (k + 5) Bool (Fin 13) (Fin 0) x}
    (h : Runs (eTM k) (ec F0 P0 (some 4) ip NF NP 0 cp out) t f) :
    ∀ n : ℕ, n ≤ L.length →
      Runs (eTM k) (ec F0 P0 (some 3) ip NF NP ((n : ℤ) - 1) cp out) (t + (n + 1)) f := by
  intro n
  induction n with
  | zero =>
    intro _
    have hs : F0 (iL k) ((0 : ℕ) - 1 : ℤ) = none := by rw [hL]; rfl
    refine e_consI F0 P0 out (by rw [hs]; exact eStep_l3_none _ _) ?_
    simpa using h
  | succ n ih =>
    intro hn
    have hs : F0 (iL k) (((n + 1 : ℕ) : ℤ) - 1) = some L[n] := by
      rw [hL, show ((n + 1 : ℕ) : ℤ) - 1 = ((n : ℕ) : ℤ) by push_cast; ring, tapeOfList_ofNat]
      simp [List.getElem?_eq_getElem (show n < L.length by omega)]
    have hn := ih (by omega)
    have hr := e_consI F0 P0 out (ip := ip) (NF := NF) (NP := NP) (cp := cp) (t := t + (n + 1)) (f := f)
      (by rw [hs]; exact eStep_l3_some _ _ _)
      (by convert hn using 2; all_goals first | rfl | (rw [moveInputPos_zero]) | (simp; done) | (simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | (push_cast; ring1) | (funext i; ring1) | (funext i; push_cast; ring1) | (funext i; simp only [hs]; push_cast; ring1) | (funext i; simp; done) | (funext i; simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | omega)
    exact runs_of_eq hr (by omega)

theorem dOf_odd (q : Fin 13) (h : q.val % 2 = 1) : (dOf q : ℤ) = -1 := by
  simp [dOf, h]

theorem dOf_even (q : Fin 13) (h : q.val % 2 = 0) : (dOf q : ℤ) = 1 := by
  simp [dOf, h]

/-- A leftward traversal, from clock cell `0` to `-T`. -/
theorem trav_odd (T : ℕ) (hC : F0 (iC k) = clkTape T) (q : Fin 13) (h5 : 5 ≤ q.val)
    (h11 : q.val ≤ 11) (hq : q.val % 2 = 1) (ip : Fin (x.length + 2))
    (NF : Fin k → ℤ → Option Bool) (NP : Fin k → ℤ) (lp : ℤ) {t : ℕ}
    {f : Config (k + 5) Bool (Fin 13) (Fin 0) x}
    (h : Runs (eTM k) (ec F0 P0 (some ⟨q.val + 1, by omega⟩) ip (NFm q NF NP (T + 2))
      (NPm q NP (T + 2)) lp (-(T : ℤ)) out) t f) :
    Runs (eTM k) (ec F0 P0 (some q) ip NF NP lp 0 out) (t + (T + 2)) f := by
  refine runs_trav F0 P0 out q h5 h11 T 0 (fun j hj => ?_) ?_ ip NF NP lp ?_
  · rw [hC, dOf_odd q hq]; simp only [clkW]; rw [if_pos (by omega)]
  · rw [hC, dOf_odd q hq]; simp only [clkW]; rw [if_neg (by push_cast; omega)]
  · convert h using 2; rw [dOf_odd q hq]; ring

/-- A rightward traversal, from clock cell `-T` to `0`. -/
theorem trav_even (T : ℕ) (hC : F0 (iC k) = clkTape T) (q : Fin 13) (h5 : 5 ≤ q.val)
    (h11 : q.val ≤ 11) (hq : q.val % 2 = 0) (ip : Fin (x.length + 2))
    (NF : Fin k → ℤ → Option Bool) (NP : Fin k → ℤ) (lp : ℤ) {t : ℕ}
    {f : Config (k + 5) Bool (Fin 13) (Fin 0) x}
    (h : Runs (eTM k) (ec F0 P0 (some ⟨q.val + 1, by omega⟩) ip (NFm q NF NP (T + 2))
      (NPm q NP (T + 2)) lp 0 out) t f) :
    Runs (eTM k) (ec F0 P0 (some q) ip NF NP lp (-(T : ℤ)) out) (t + (T + 2)) f := by
  refine runs_trav F0 P0 out q h5 h11 T (-(T : ℤ)) (fun j hj => ?_) ?_ ip NF NP lp ?_
  · rw [hC, dOf_even q hq]; simp only [clkW]; rw [if_pos (by omega)]
  · rw [hC, dOf_even q hq]; simp only [clkW]; rw [if_neg (by push_cast; omega)]
  · convert h using 2; rw [dOf_even q hq]; ring

/-- The tapes of `N` after `r` erasing traversals. -/
def ER (T : ℕ) (NF : Fin k → ℤ → Option Bool) (s : Fin k → ℤ) (r : ℕ) : Fin k → ℤ → Option Bool :=
  fun i => eraseIv (NF i) (s i) (r * (T + 2))

/-- The heads of `N` after `r` erasing traversals. -/
def EPs (T : ℕ) (s : Fin k → ℤ) (r : ℕ) : Fin k → ℤ := fun i => s i + (r * (T + 2) : ℕ)

theorem NFm_ER (T : ℕ) (q : Fin 13) (hq : 7 ≤ q.val) (NF : Fin k → ℤ → Option Bool)
    (s : Fin k → ℤ) (r : ℕ) : NFm q (ER T NF s r) (EPs T s r) (T + 2) = ER T NF s (r + 1) := by
  funext i
  simp only [NFm, hq, if_true, ER, EPs]
  rw [eraseIv_eraseIv]
  congr 1; ring

theorem NPm_EP (T : ℕ) (q : Fin 13) (hq : 7 ≤ q.val) (s : Fin k → ℤ) (r : ℕ) :
    NPm q (EPs T s r) (T + 2) = EPs T s (r + 1) := by
  funext i
  simp only [NPm, hq, if_true, EPs]
  push_cast; ring

theorem NFm_left (q : Fin 13) (hq : q.val < 7) (NF : Fin k → ℤ → Option Bool) (NP : Fin k → ℤ)
    (j : ℕ) : NFm q NF NP j = NF := by
  funext i; simp only [NFm, if_neg (show ¬ 7 ≤ q.val by omega)]

theorem NPm_left (q : Fin 13) (hq : q.val < 7) (NP : Fin k → ℤ) (j : ℕ) :
    NPm q NP j = fun i => NP i - j := by
  funext i; simp only [NPm, if_neg (show ¬ 7 ≤ q.val by omega)]

/-- **The reset runs** from the end of pass 1 (log `tapeOfList L` with its head at `|L|`, clock
head at `1`) to blank-erased intervals around the heads of `N`. -/
theorem runs_eTM (T : ℕ) (L : List Bool) (hL : F0 (iL k) = tapeOfList L)
    (hC : F0 (iC k) = clkTape T) (ip : Fin (x.length + 2)) (NF : Fin k → ℤ → Option Bool)
    (NP : Fin k → ℤ) :
    ∃ t, t ≤ ip.val + L.length + 7 * T + 20 ∧
      Runs (eTM k) (ec F0 P0 (some 0) ip NF NP L.length 1 out) t
        (ec F0 P0 none ⟨1, by omega⟩ (ER T NF (fun i => NP i - (2 * T + 5)) 5)
          (EPs T (fun i => NP i - (2 * T + 5)) 5) 0 (1 - T) out) := by
  set s : Fin k → ℤ := fun i => NP i - (2 * T + 5) with hs
  set one : Fin (x.length + 2) := ⟨1, by omega⟩ with hone
  have h12 : Runs (eTM k) (ec F0 P0 (some 12) one (ER T NF s 5) (EPs T s 5) 0 (-(T : ℤ)) out) 1
      (ec F0 P0 none one (ER T NF s 5) (EPs T s 5) 0 (1 - T) out) := by
    have := e_halt F0 P0 out (q := 12) (ip := one) (NF := ER T NF s 5) (NP := EPs T s 5) (lp := 0)
      (cp := -(T : ℤ)) (eStep_s12 _ _ _)
    convert this using 2
    all_goals first | rfl | (rw [moveInputPos_zero]) | (simp; done) | (simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | (push_cast; ring1) | (funext i; ring1) | (funext i; push_cast; ring1) | (funext i; simp only [hs]; push_cast; ring1) | (funext i; simp; done) | (funext i; simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | omega
  have h11 := trav_odd F0 P0 out T hC 11 (by decide) (by decide) (by decide) one (ER T NF s 4)
    (EPs T s 4) 0 (t := 1) (by rw [NFm_ER T 11 (by decide), NPm_EP T 11 (by decide)]; exact h12)
  have h10 := trav_even F0 P0 out T hC 10 (by decide) (by decide) (by decide) one (ER T NF s 3)
    (EPs T s 3) 0 (by rw [NFm_ER T 10 (by decide), NPm_EP T 10 (by decide)]; exact h11)
  have h9 := trav_odd F0 P0 out T hC 9 (by decide) (by decide) (by decide) one (ER T NF s 2)
    (EPs T s 2) 0 (by rw [NFm_ER T 9 (by decide), NPm_EP T 9 (by decide)]; exact h10)
  have h8 := trav_even F0 P0 out T hC 8 (by decide) (by decide) (by decide) one (ER T NF s 1)
    (EPs T s 1) 0 (by rw [NFm_ER T 8 (by decide), NPm_EP T 8 (by decide)]; exact h9)
  have h7 := trav_odd F0 P0 out T hC 7 (by decide) (by decide) (by decide) one (ER T NF s 0)
    (EPs T s 0) 0 (by rw [NFm_ER T 7 (by decide), NPm_EP T 7 (by decide)]; exact h8)
  have hE0 : ER T NF s 0 = NF := by funext i; simp [ER]
  have hP0 : EPs T s 0 = s := by funext i; simp [EPs]
  rw [hE0, hP0] at h7
  have h6 := trav_even F0 P0 out T hC 6 (by decide) (by decide) (by decide) one NF
    (fun i => NP i - (T + 3)) 0 (by
      rw [NFm_left 6 (by decide), NPm_left 6 (by decide)]
      convert h7 using 2
      all_goals first | rfl | (rw [moveInputPos_zero]) | (simp; done) | (simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | (push_cast; ring1) | (funext i; ring1) | (funext i; push_cast; ring1) | (funext i; simp only [hs]; push_cast; ring1) | (funext i; simp; done) | (funext i; simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | omega)
  have h5 := trav_odd F0 P0 out T hC 5 (by decide) (by decide) (by decide) one NF
    (fun i => NP i - 1) 0 (by
      rw [NFm_left 5 (by decide), NPm_left 5 (by decide)]
      convert h6 using 2
      all_goals first | rfl | (rw [moveInputPos_zero]) | (simp; done) | (simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | (push_cast; ring1) | (funext i; ring1) | (funext i; push_cast; ring1) | (funext i; simp only [hs]; push_cast; ring1) | (funext i; simp; done) | (funext i; simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | omega)
  have h4 : Runs (eTM k) (ec F0 P0 (some 4) one NF NP 0 1 out) _ _ :=
    e_cons F0 P0 out (eStep_s4 _ _ _) (by
      convert h5 using 2
      all_goals first | rfl | (rw [moveInputPos_zero]) | (simp; done) | (simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | (push_cast; ring1) | (funext i; ring1) | (funext i; push_cast; ring1) | (funext i; simp only [hs]; push_cast; ring1) | (funext i; simp; done) | (funext i; simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | omega)
  have hlog := runs_logLoop F0 P0 out L hL one NF NP 1 h4 L.length le_rfl
  have h2 : Runs (eTM k) (ec F0 P0 (some 2) one NF NP L.length 1 out) _ _ :=
    e_consI F0 P0 out (eStep_l2 _ _ _) (by convert hlog using 2; all_goals first | rfl | (rw [moveInputPos_zero]) | (simp; done) | (simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | (push_cast; ring1) | (funext i; ring1) | (funext i; push_cast; ring1) | (funext i; simp only [hs]; push_cast; ring1) | (funext i; simp; done) | (funext i; simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | omega)
  have hin := runs_inLoop F0 P0 out NF NP L.length 1 h2 (ip.val - 1) (moveInputPos ip (-1))
    (by
      have := val_moveInputPos_eq ip (-1)
      simp only [SignType.coe_neg, SignType.coe_one] at this
      omega)
    (by have := ip.isLt; omega)
  have h0 := e_consI F0 P0 out (q := 0) (ip := ip) (NF := NF) (NP := NP) (lp := L.length) (cp := 1)
    (eStep_in0 _ _ _) (by simpa using hin)
  exact ⟨_, by omega, h0⟩

end Whole

end Pipe
end Foundations
