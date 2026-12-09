import SigabaNeoStd.Machines.Compose.LinCost
import SigabaNeoStd.Machines.Prog.FrameIO

/-!
# Carry-along composition of explicit machines

Many constructions run the machine of a sub-implementation (a PRG's `G`, a PRF's `F`, a
compression function, a MAC) on part of their data while **keeping other data aside**: the stream
cipher runs `G(k)` and XORs it into the message, encrypt-then-MAC runs `E` and then the MAC on the
ciphertext, Merkle–Damgård runs the compression function on the chaining value and a block. The
standard library's sequential composition (`Machine.andThen`, `Machine.andThenLin`) passes a single
word from one machine to the next. This file adds the missing piece: **run an arbitrary machine
`M` (no oracles, unknown tapes and states, only its `run` law and clock) on the first frame of the
input and carry the rest of the input along unchanged.**

## The combinator `onFirst`

`Foundations.Carry.onFirst M n : Machine` on the input `frame u ++ rest` (at most `n` bits;
`frame u = encodeTuple [u]` is cslib's framing, so `encodeTuple (u :: vs) = frame u ++ encodeTuple vs`)
outputs `frame w ++ rest` for `w ← M.run u`:

* **`run_onFirst`**: `(onFirst M n).run (frame u ++ rest) = (M.run u).map (fun w => frame w ++ rest)`
  whenever `(frame u ++ rest).length ≤ n` (`M` runs under its own clock `M.time`, exactly as in
  `Machine.run`, whether or not it halts);
* **`cost_onFirst_le`**: `(onFirst M n).cost ≤ onFirstFactor n * M.cost` with
  `onFirstFactor n = 4 n + 15921400` (`time_onFirst_le`: `time ≤ 13 M.time + 4 n + 15`;
  `descLen_onFirst_le`: `descLen ≤ 15921360 · M.cost`);
* **`deterministic_onFirst`**: deterministic if `M` is.

The machine has the `M.tapes` work tapes of `M` and four more (the input buffer `tU`, its boundary
flag `tF`, the output buffer `tW`, the clock `tC`), and five phases (`MultiTapePTM.seq`):

1. the digit-counter preparation of `Machine.andThenLin` (`DigitPrep.dprepTM`, `h + 6` states for
   the `h ≤ Nat.size M.time` digits of the clock) writes the unary clock of `M.time` cells and the
   flag of a virtual input, using the work tapes of `M` and the buffer as tracks;
2. `splitTM` (4 states) parses the first frame of the real input onto the buffer and rewinds it;
   the input head stays on the first bit of `rest` (`split_runs`, `3 |u| + 3` steps);
3. `M` itself, its input read from the buffer (`inputFromTape`), its output written to the output
   buffer (`outputToTape`), under the clock (`withClock`): exactly `2 M.time + 1` steps, and its
   final configuration is that of `M.time` steps of `M` (`law_A`);
4. `rewTM` rewinds the output buffer while consuming the rest of the clock (`M.time + 3` steps);
5. `joinTM` (4 states) emits the frame of the output buffer and then copies the rest of the real
   input (`join_runs`, `2 |w| + |rest| + 2` steps).

All phases but `M` itself are fixed machines, so the description length is that of `M` times a
constant (the states of the preparation are absorbed as in `Machine.digit_core`).

## Carry-along composition with a preparation and a post-processing

`carry P M Q n = P.andThenLin ((onFirst M n).andThenLin Q)`: a preparation `P` (typically a tape
program, `XProg.toMachineT`) writes `frame u ++ rest` (the sub-machine's input word `u`, then the
data kept aside), `M` runs on `u`, and the post-processing `Q` reads `frame w ++ rest`:

* `run_carry`, **`run_carry_of`** (if `P.run x = pure (frame u ++ rest)`, the law is
  `(M.run u).bind (fun w => Q.run (frame w ++ rest))`), `run_carry_tuple` (the same with tuples:
  `P` outputs `encodeTuple (u :: vs)`, `Q` reads `encodeTuple (w :: vs)`);
* **`cost_carry_le`**: `cost ≤ carryFactor P Q n * M.cost`,
  `carryFactor P Q n = 250000000000 · P.cost · Q.cost · onFirstFactor n`;
* `deterministic_carry`; `deterministic_andThenLin` (missing from the library).

**Several calls.** Since the output of `onFirst` is again a tuple, calls compose: to run `M₁`
then `M₂` (e.g. encrypt-then-MAC, or a fixed number of compression rounds) chain
`P.andThenLin ((onFirst M₁ n₁).andThenLin (R.andThenLin ((onFirst M₂ n₂).andThenLin Q)))`, where the
middle tape program `R` moves the next sub-input to the front of the tuple; the cost stays linear in
each sub-machine's cost for fixed tape programs (`Machine.cost_andThenLin_le_mul`). A number of
calls that depends on the input (Merkle–Damgård over a variable number of blocks) needs a loop
around `onFirst`, which is not provided here.
-/

namespace Foundations.Carry

open SigabaNeo SigabaNeo.Compose Cslib Turing MultiTapeMachine

variable {k : ℕ} {x : List Bool}

/-! ### Tapes and configurations -/

/-- The buffer holding the input of the sub-machine. -/
def tU (k : ℕ) : Fin (k + 2 + 1 + 1) := ⟨k, by omega⟩
/-- The boundary flag of the buffered input. -/
def tF (k : ℕ) : Fin (k + 2 + 1 + 1) := ⟨k + 1, by omega⟩
/-- The buffer receiving the output of the sub-machine. -/
def tW (k : ℕ) : Fin (k + 2 + 1 + 1) := ⟨k + 2, by omega⟩
/-- The clock. -/
def tC (k : ℕ) : Fin (k + 2 + 1 + 1) := ⟨k + 3, by omega⟩

/-- A configuration of the composed machine, its tapes and heads given as functions. -/
def kc {S : Type} (q : Option S) (ip : Fin (x.length + 2)) (F : Fin (k + 2 + 1 + 1) → ℤ → Option Bool)
    (P : Fin (k + 2 + 1 + 1) → ℤ) (out : List Bool) : Config (k + 2 + 1 + 1) Bool S (Fin 0) x :=
  ⟨⟨q, ip, F, P, out⟩, fun o => o.elim0⟩

/-- Every configuration is a `kc`. -/
theorem eq_kc {S : Type} (c : Config (k + 2 + 1 + 1) Bool S (Fin 0) x) :
    c = kc c.tapes.state c.tapes.inputPos c.tapes.workTapes c.tapes.workTapePos c.tapes.output :=
  Config.ext rfl (funext fun o => o.elim0)

@[simp] theorem kc_state {S : Type} (q : Option S) (ip : Fin (x.length + 2))
    (F : Fin (k + 2 + 1 + 1) → ℤ → Option Bool) (P : Fin (k + 2 + 1 + 1) → ℤ) (out : List Bool) :
    (kc q ip F P out).tapes.state = q := rfl

theorem kc_eq {S : Type} {q q' : Option S} {ip ip' : Fin (x.length + 2)}
    {F F' : Fin (k + 2 + 1 + 1) → ℤ → Option Bool} {P P' : Fin (k + 2 + 1 + 1) → ℤ}
    {out out' : List Bool} (hq : q = q') (hip : ip.val = ip'.val) (hF : F = F') (hP : P = P')
    (ho : out = out') : kc q ip F P out = kc q' ip' F' P' out' := by
  subst hq hF hP ho; rw [Fin.ext hip]

/-- An action on one tape `j` only (write `wr`, move `d`), moving the input head by `di` and
emitting `o`. -/
def actOn {S : Type} (j : Fin (k + 2 + 1 + 1)) (di : SignType) (wr : Option (Option Bool))
    (d : SignType) (o : Option Bool) (q : Option S) : Turing.Action (k + 2 + 1 + 1) Bool S :=
  ⟨di, fun i => if i = j then (wr, d) else (none, 0), o, q⟩

theorem kc_step {S : Type} (q q' : Option S) (ip : Fin (x.length + 2))
    (F : Fin (k + 2 + 1 + 1) → ℤ → Option Bool) (P : Fin (k + 2 + 1 + 1) → ℤ) (out : List Bool)
    (j : Fin (k + 2 + 1 + 1)) (di : SignType) (wr : Option (Option Bool)) (d : SignType)
    (o : Option Bool) (sym : Fin 0 → Option Bool) (mv : Fin 0 → SignType) :
    (kc q ip F P out).step (actOn j di wr d o q') sym mv =
      kc q' (moveInputPos ip di) (Function.update F j (upd (F j) (P j) wr))
        (Function.update P j (P j + d)) (out ++ o.toList) := by
  refine Config.ext ?_ (funext fun o => o.elim0)
  refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl
  · by_cases h : i = j
    · subst h; rcases wr with _ | s <;> simp [kc, actOn, Config.step, Turing.Action.apply, upd]
    · simp [kc, actOn, Config.step, Turing.Action.apply, h]
  · by_cases h : i = j
    · subst h; simp [kc, actOn, Config.step, Turing.Action.apply]
    · simp [kc, actOn, Config.step, Turing.Action.apply, h]

/-- One step of a machine whose transitions are a coin-independent function of the state, the
input symbol and the work symbols. -/
theorem kc_one {S : Type} (M : MultiTapePTM (k + 2 + 1 + 1) Bool S (Fin 0))
    (f : S → Option Bool → (Fin (k + 2 + 1 + 1) → Option Bool) → Turing.Action (k + 2 + 1 + 1) Bool S)
    (hM : ∀ q a w o b, M.tr q a w o b = .step (f q a w) Fin.elim0 Fin.elim0) (q : S)
    (ip : Fin (x.length + 2)) (F : Fin (k + 2 + 1 + 1) → ℤ → Option Bool)
    (P : Fin (k + 2 + 1 + 1) → ℤ) (out : List Bool) :
    law M 1 (kc (some q) ip F P out) =
      PMF.pure ((kc (some q) ip F P out).step
        (f q (kc (some q) ip F P out).tapes.inputSymbol (fun i => F i (P i))) Fin.elim0 Fin.elim0) :=
  law_one_det _ _ rfl _ _ _ (fun b => hM _ _ _ _ b)

theorem inputSymbol_kc {S : Type} (q : Option S) (ip : Fin (x.length + 2))
    (F : Fin (k + 2 + 1 + 1) → ℤ → Option Bool) (P : Fin (k + 2 + 1 + 1) → ℤ) (out : List Bool)
    (p : ℕ) (a : Bool) (hip : ip.val = 1 + p) (hx : x[p]? = some a) :
    (kc q ip F P out).tapes.inputSymbol = some a := by
  have hp : p < x.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hx; exact absurd hx (by simp)
  rw [inputSymbolInner p hip hp]
  rw [List.getElem?_eq_getElem hp] at hx
  exact hx

theorem inputSymbol_kc_end {S : Type} (q : Option S) (ip : Fin (x.length + 2))
    (F : Fin (k + 2 + 1 + 1) → ℤ → Option Bool) (P : Fin (k + 2 + 1 + 1) → ℤ) (out : List Bool)
    (hip : ip.val = x.length + 1) : (kc q ip F P out).tapes.inputSymbol = none :=
  inputSymbol_eq_none_of_boundary (Or.inr hip)

theorem moveInputPos_one (ip : Fin (x.length + 2)) (h : ip.val ≤ x.length) :
    (moveInputPos ip 1).val = ip.val + 1 := by
  have := val_moveInputPos_eq ip 1
  simp only [SignType.coe_one] at this
  omega

/-! ### The frame of a word -/

theorem frame_get_true (u rest : List Bool) (j : ℕ) (hj : j < u.length) :
    (MultiTapeTM.frame u ++ rest)[2 * j]? = some true := by
  induction u generalizing j with
  | nil => simp at hj
  | cons b u ih =>
    rw [Tape.Prog.frame_cons]
    cases j with
    | zero => simp
    | succ j =>
      rw [show 2 * (j + 1) = 2 * j + 2 by ring]
      simpa using ih j (by simp at hj; omega)

theorem frame_get_bit (u rest : List Bool) (j : ℕ) (hj : j < u.length) :
    (MultiTapeTM.frame u ++ rest)[2 * j + 1]? = some u[j] := by
  induction u generalizing j with
  | nil => simp at hj
  | cons b u ih =>
    rw [Tape.Prog.frame_cons]
    cases j with
    | zero => simp
    | succ j =>
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring]
      simpa using ih j (by simp at hj; omega)

theorem frame_get_end (u rest : List Bool) :
    (MultiTapeTM.frame u ++ rest)[2 * u.length]? = some false := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [Tape.Prog.frame_cons, List.length_cons, show 2 * (u.length + 1) = 2 * u.length + 2 by ring]
    simp only [List.cons_append, List.getElem?_cons_succ]
    exact ih

theorem frame_drop (u rest : List Bool) :
    (MultiTapeTM.frame u ++ rest).drop (2 * u.length + 1) = rest := by
  rw [← Tape.Prog.length_frame, List.drop_left]


/-! ### The split: the first frame of the input onto the buffer -/

/-- The actions of the split: `0` reads a frame bit marker, `1` copies a bit to the buffer, `2`
and `3` rewind the buffer. -/
def splitAct (k : ℕ) (q : Fin 4) (a b : Option Bool) : Turing.Action (k + 2 + 1 + 1) Bool (Fin 4) :=
  if q.val = 0 then
    (match a with
     | some true => actOn (tU k) 1 none 0 none (some 1)
     | some false => actOn (tU k) 1 none 0 none (some 2)
     | none => actOn (tU k) 0 none 0 none (some 2))
  else if q.val = 1 then
    (match a with
     | some c => actOn (tU k) 1 (some (some c)) 1 none (some 0)
     | none => actOn (tU k) 0 none 0 none (some 2))
  else if q.val = 2 then actOn (tU k) 0 none (-1) none (some 3)
  else
    (match b with
     | some _ => actOn (tU k) 0 none (-1) none (some 3)
     | none => actOn (tU k) 0 none 1 none none)

/-- **The split**: copy the word of the first frame of the input onto the buffer, leave the input
head on the first symbol after the frame, and rewind the buffer. -/
def splitTM (k : ℕ) : MultiTapePTM (k + 2 + 1 + 1) Bool (Fin 4) (Fin 0) where
  initial := 0
  tr q a w _ := fun _ => .step (splitAct k q a (w (tU k))) Fin.elim0 Fin.elim0

section Split

variable (F₀ : Fin (k + 2 + 1 + 1) → ℤ → Option Bool) (P₀ : Fin (k + 2 + 1 + 1) → ℤ)
  (out : List Bool) (u rest : List Bool)

/-- The end of the split. -/
def splitEnd (hx : x = MultiTapeTM.frame u ++ rest) : Config (k + 2 + 1 + 1) Bool (Fin 4) (Fin 0) x :=
  kc none ⟨2 * u.length + 2, by rw [hx, List.length_append, Tape.Prog.length_frame]; omega⟩
    (Function.update F₀ (tU k) (tapeOfList u)) P₀ out

theorem split_one (q : Fin 4) (ip : Fin (x.length + 2)) (F : Fin (k + 2 + 1 + 1) → ℤ → Option Bool)
    (P : Fin (k + 2 + 1 + 1) → ℤ) :
    law (splitTM k) 1 (kc (some q) ip F P out) =
      PMF.pure ((kc (some q) ip F P out).step
        (splitAct k q (kc (x := x) (some q) ip F P out).tapes.inputSymbol (F (tU k) (P (tU k))))
          Fin.elim0 Fin.elim0) :=
  kc_one (splitTM k) (fun q a w => splitAct k q a (w (tU k))) (fun _ _ _ _ _ => rfl) q ip F P out

/-- The rewinding of the buffer, from the head at `i - 1`. -/
theorem split_rew (hx : x = MultiTapeTM.frame u ++ rest) (hP : P₀ (tU k) = 0) :
    ∀ i (hi : i ≤ u.length),
      Runs (splitTM k) (kc (some 3) ⟨2 * u.length + 2, by
          rw [hx, List.length_append, Tape.Prog.length_frame]; omega⟩
          (Function.update F₀ (tU k) (tapeOfList u)) (Function.update P₀ (tU k) ((i : ℤ) - 1)) out)
        (i + 1) (splitEnd F₀ P₀ out u rest hx) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine runs_halt (by simp) ?_ rfl
    rw [split_one]
    have hs : (Function.update F₀ (tU k) (tapeOfList u)) (tU k)
        ((Function.update P₀ (tU k) (((0 : ℕ) : ℤ) - 1)) (tU k)) = none := by
      simp only [Function.update_self]; rfl
    rw [hs]
    simp (config := {decide := true}) only [splitAct, ite_true, ite_false]
    rw [kc_step]
    unfold splitEnd
    congr 1
    refine kc_eq rfl (by simp) (by simp [upd]) ?_ (by simp)
    rw [Function.update_idem]; funext l
    by_cases hl : l = tU k
    · subst hl; simp [hP]
    · simp [hl]
  | succ i ih =>
    intro hi
    refine runs_cons (by simp) (split_one ..) ?_
    have hs : (Function.update F₀ (tU k) (tapeOfList u)) (tU k)
        ((Function.update P₀ (tU k) (((i + 1 : ℕ) : ℤ) - 1)) (tU k)) = some u[i] := by
      simp only [Function.update_self]
      rw [show ((i + 1 : ℕ) : ℤ) - 1 = ((i : ℕ) : ℤ) by push_cast; ring, tapeOfList_ofNat]
      exact List.getElem?_eq_getElem (by omega)
    rw [hs]
    simp (config := {decide := true}) only [splitAct, ite_true, ite_false]
    rw [kc_step]
    convert ih (by omega) using 1
    refine kc_eq rfl (by simp) (by simp [upd]) ?_ (by simp)
    rw [Function.update_idem]; congr 1
    simp; push_cast; ring

theorem lt_len (hx : x = MultiTapeTM.frame u ++ rest) (j : ℕ) (hj : j ≤ u.length) :
    1 + 2 * j < x.length + 2 := by
  rw [hx, List.length_append, Tape.Prog.length_frame]; omega

/-- The parsing of the frame, from the bit `j` on. -/
theorem split_parse (hx : x = MultiTapeTM.frame u ++ rest) (hP : P₀ (tU k) = 0) :
    ∀ m j (h : j + m = u.length),
      Runs (splitTM k) (kc (some 0) ⟨1 + 2 * j, lt_len u rest hx j (by omega)⟩
          (Function.update F₀ (tU k) (tapeOfList (u.take j)))
          (Function.update P₀ (tU k) (j : ℤ)) out)
        (2 * m + u.length + 3) (splitEnd F₀ P₀ out u rest hx) := by
  have hxl : x.length = 2 * u.length + 1 + rest.length := by
    rw [hx, List.length_append, Tape.Prog.length_frame]
  intro m
  induction m with
  | zero =>
    intro j hj
    obtain rfl : j = u.length := by omega
    have e1 : (kc (x := x) (some (0 : Fin 4)) ⟨1 + 2 * u.length, lt_len u rest hx _ le_rfl⟩
        (Function.update F₀ (tU k) (tapeOfList (u.take u.length)))
        (Function.update P₀ (tU k) (u.length : ℤ)) out).tapes.inputSymbol = some false :=
      inputSymbol_kc _ _ _ _ _ (2 * u.length) false rfl (by rw [hx]; exact frame_get_end u rest)
    refine runs_of_eq (runs_cons (by simp) (split_one ..) ?_) (by omega : u.length + 1 + 1 + 1 = 2 * 0 + u.length + 3)
    rw [e1]
    simp (config := {decide := true}) only [splitAct, ite_true, ite_false]
    rw [kc_step]
    refine runs_cons (by simp) (split_one ..) ?_
    simp (config := {decide := true}) only [splitAct, ite_true, ite_false]
    rw [kc_step]
    convert split_rew F₀ P₀ out u rest hx hP u.length le_rfl using 1
    refine kc_eq rfl ?_ ?_ ?_ (by simp)
    · have h1 := moveInputPos_one (x := x) ⟨1 + 2 * u.length, lt_len u rest hx _ le_rfl⟩
        (by simp only; omega)
      have h2 := moveInputPos_zero (moveInputPos (⟨1 + 2 * u.length, lt_len u rest hx _ le_rfl⟩ :
        Fin (x.length + 2)) 1)
      rw [h2, h1]; ring
    · simp [upd, List.take_length]
    · simp only [Function.update_idem, Function.update_self]
      congr 1; try simp
  | succ m ih =>
    intro j hj
    have e1 : (kc (x := x) (some (0 : Fin 4)) ⟨1 + 2 * j, lt_len u rest hx j (by omega)⟩
        (Function.update F₀ (tU k) (tapeOfList (u.take j)))
        (Function.update P₀ (tU k) (j : ℤ)) out).tapes.inputSymbol = some true :=
      inputSymbol_kc _ _ _ _ _ (2 * j) true rfl (by rw [hx]; exact frame_get_true u rest j (by omega))
    refine runs_of_eq (runs_cons (by simp) (split_one ..) ?_)
      (by omega : 2 * m + u.length + 3 + 1 + 1 = 2 * (m + 1) + u.length + 3)
    rw [e1]
    simp (config := {decide := true}) only [splitAct, ite_true, ite_false]
    rw [kc_step]
    have hip : (moveInputPos (⟨1 + 2 * j, lt_len u rest hx j (by omega)⟩ : Fin (x.length + 2)) 1).val
        = 1 + (2 * j + 1) := by
      rw [moveInputPos_one _ (by simp only; omega)]; ring
    have e2 : (kc (x := x) (some (1 : Fin 4))
        (moveInputPos (⟨1 + 2 * j, lt_len u rest hx j (by omega)⟩ : Fin (x.length + 2)) 1)
        (Function.update (Function.update F₀ (tU k) (tapeOfList (u.take j))) (tU k)
          (upd (Function.update F₀ (tU k) (tapeOfList (u.take j)) (tU k))
            (Function.update P₀ (tU k) (j : ℤ) (tU k)) none))
        (Function.update (Function.update P₀ (tU k) (j : ℤ)) (tU k)
          (Function.update P₀ (tU k) (j : ℤ) (tU k) + ((0 : SignType) : ℤ)))
        (out ++ (none : Option Bool).toList)).tapes.inputSymbol = some u[j] :=
      inputSymbol_kc _ _ _ _ _ (2 * j + 1) u[j] hip
        (by have hb := frame_get_bit u rest j (by omega); rw [← hx] at hb; exact hb)
    refine runs_cons (by simp) (split_one ..) ?_
    rw [e2]
    simp (config := {decide := true}) only [splitAct, ite_true, ite_false]
    rw [kc_step]
    convert ih (j + 1) (by omega) using 1
    refine kc_eq rfl ?_ ?_ ?_ (by simp)
    · rw [moveInputPos_one _ (by rw [hip]; omega), hip]; ring
    · simp only [Function.update_idem, Function.update_self, upd]
      congr 1
      have hl : (u.take j).length = j := by simp; omega
      have := tapeOfList_append_single (u.take j) u[j]
      rw [hl] at this
      rw [List.take_succ_eq_append_getElem (by omega), this]
      simp
    · simp only [Function.update_idem, Function.update_self]
      congr 1; try simp

/-- **The split runs** `3 |u| + 3` steps from a blank buffer. -/
theorem split_runs (hx : x = MultiTapeTM.frame u ++ rest) (hF : F₀ (tU k) = fun _ => none)
    (hP : P₀ (tU k) = 0) :
    Runs (splitTM k) (kc (some 0) 1 F₀ P₀ out) (3 * u.length + 3) (splitEnd F₀ P₀ out u rest hx) := by
  convert split_parse F₀ P₀ out u rest hx hP u.length 0 (by omega) using 1
  · refine kc_eq rfl (by simp) ?_ ?_ rfl
    · rw [List.take_zero, AndThen.tapeOfList_nil, ← hF, Function.update_eq_self]
    · simp only [Nat.cast_zero]; rw [← hP, Function.update_eq_self]
  · ring

end Split


/-! ### The join: the frame of the output buffer, then the rest of the input -/

/-- The actions of the join: `0` reads a bit of the output buffer (emitting the bit marker, or the
end marker), `1`, `2` emit the bit `false`, `true` and advance, `3` copies the rest of the input. -/
def joinAct (k : ℕ) (q : Fin 4) (a b : Option Bool) : Turing.Action (k + 2 + 1 + 1) Bool (Fin 4) :=
  if q.val = 0 then
    (match b with
     | some c => actOn (tW k) 0 none 0 (some true) (some (if c then 2 else 1))
     | none => actOn (tW k) 0 none 0 (some false) (some 3))
  else if q.val = 1 then actOn (tW k) 0 none 1 (some false) (some 0)
  else if q.val = 2 then actOn (tW k) 0 none 1 (some true) (some 0)
  else
    (match a with
     | some c => actOn (tW k) 1 none 0 (some c) (some 3)
     | none => actOn (tW k) 0 none 0 none none)

/-- **The join**: emit the frame of the word on the output buffer, then copy the rest of the
input. -/
def joinTM (k : ℕ) : MultiTapePTM (k + 2 + 1 + 1) Bool (Fin 4) (Fin 0) where
  initial := 0
  tr q a w _ := fun _ => .step (joinAct k q a (w (tW k))) Fin.elim0 Fin.elim0

section Join

theorem join_one (q : Fin 4) (ip : Fin (x.length + 2)) (F : Fin (k + 2 + 1 + 1) → ℤ → Option Bool)
    (P : Fin (k + 2 + 1 + 1) → ℤ) (out : List Bool) :
    law (joinTM k) 1 (kc (some q) ip F P out) =
      PMF.pure ((kc (some q) ip F P out).step
        (joinAct k q (kc (x := x) (some q) ip F P out).tapes.inputSymbol (F (tW k) (P (tW k))))
          Fin.elim0 Fin.elim0) :=
  kc_one (joinTM k) (fun q a w => joinAct k q a (w (tW k))) (fun _ _ _ _ _ => rfl) q ip F P out

theorem update_upd_none (F : Fin (k + 2 + 1 + 1) → ℤ → Option Bool) (j : Fin (k + 2 + 1 + 1))
    (h : ℤ) : Function.update F j (upd (F j) h none) = F := by
  simp [upd]

/-- The copy of the rest of the input. -/
theorem join_copy (F : Fin (k + 2 + 1 + 1) → ℤ → Option Bool) (P : Fin (k + 2 + 1 + 1) → ℤ) :
    ∀ (r : List Bool) (p : ℕ) (out : List Bool) (hp : p + r.length = x.length)
      (hd : x.drop p = r),
      Runs (joinTM k) (kc (x := x) (some 3) ⟨p + 1, by omega⟩ F P out) (r.length + 1)
        (kc (x := x) none ⟨x.length + 1, by omega⟩ F P (out ++ r)) := by
  intro r
  induction r with
  | nil =>
    intro p out hp _
    refine runs_halt (by simp) ?_ rfl
    rw [join_one, inputSymbol_kc_end _ _ _ _ _ (by simp at hp; simp only; omega)]
    simp (config := {decide := true}) only [joinAct, ite_false]
    rw [kc_step]
    congr 1
    refine kc_eq rfl (by simp; omega) (update_upd_none F _ _) ?_ (by simp)
    simp
  | cons c r ih =>
    intro p out hp hd
    have hc : x[p]? = some c := by
      rw [← List.head?_drop, hd]; rfl
    refine runs_cons (by simp) (join_one ..) ?_
    rw [inputSymbol_kc _ _ _ _ _ p c (by simp only; omega) hc]
    simp (config := {decide := true}) only [joinAct, ite_false]
    rw [kc_step]
    convert ih (p + 1) (out ++ [c]) (by simp at hp; omega)
      (by rw [← List.drop_drop, hd]; rfl) using 1
    · refine kc_eq rfl ?_ (update_upd_none F _ _) (by simp) (by simp)
      rw [moveInputPos_one _ (by simp only; simp at hp; omega)]
    · simp

/-- The bits of the output buffer emitted so far. -/
def emitted (y : List Bool) (j : ℕ) : List Bool := (y.take j).flatMap (fun b => [true, b])

/-- The emission of the frame of the output buffer, from its bit `j` on. -/
theorem join_emit (F : Fin (k + 2 + 1 + 1) → ℤ → Option Bool) (P : Fin (k + 2 + 1 + 1) → ℤ)
    (y r : List Bool) (p : ℕ) (out : List Bool) (hp : p + r.length = x.length) (hd : x.drop p = r)
    (hF : F (tW k) = tapeOfList y) :
    ∀ m j (h : j + m = y.length),
      Runs (joinTM k) (kc (x := x) (some 0) ⟨p + 1, by omega⟩ F (Function.update P (tW k) (j : ℤ))
          (out ++ emitted y j))
        (2 * m + r.length + 2)
        (kc (x := x) none ⟨x.length + 1, by omega⟩ F (Function.update P (tW k) (y.length : ℤ))
          (out ++ (MultiTapeTM.frame y ++ r))) := by
  intro m
  induction m with
  | zero =>
    intro j hj
    obtain rfl : j = y.length := by omega
    refine runs_of_eq (runs_cons (by simp) (join_one ..) ?_) (by omega : r.length + 1 + 1 = 2 * 0 + r.length + 2)
    have hs : F (tW k) (Function.update P (tW k) (y.length : ℤ) (tW k)) = none := by
      rw [Function.update_self, hF, tapeOfList_ofNat]; simp
    rw [hs]
    simp (config := {decide := true}) only [joinAct, ite_true]
    rw [kc_step]
    convert join_copy F (Function.update P (tW k) (y.length : ℤ)) r p
      (out ++ emitted y y.length ++ [false]) hp hd using 1
    · refine kc_eq rfl (by simp) (update_upd_none F _ _) ?_ (by simp)
      simp
    · congr 1
      rw [emitted, List.take_length, MultiTapeTM.frame]
      simp only [List.append_assoc]
  | succ m ih =>
    intro j hj
    have hj' : j < y.length := by omega
    refine runs_of_eq (runs_cons (by simp) (join_one ..) ?_)
      (by omega : 2 * m + r.length + 2 + 1 + 1 = 2 * (m + 1) + r.length + 2)
    have hs : F (tW k) (Function.update P (tW k) (j : ℤ) (tW k)) = some y[j] := by
      rw [Function.update_self, hF, tapeOfList_ofNat]; exact List.getElem?_eq_getElem hj'
    rw [hs]
    simp (config := {decide := true}) only [joinAct, ite_true]
    rw [kc_step]
    refine runs_cons (by simp) (join_one ..) ?_
    have hy : emitted y (j + 1) = emitted y j ++ [true, y[j]] := by
      rw [emitted, emitted, List.take_succ_eq_append_getElem hj', List.flatMap_append]; rfl
    cases hc : y[j]
    all_goals
      simp (config := {decide := true}) only [joinAct, ite_true, ite_false, Bool.false_eq_true]
      rw [kc_step]
      convert ih (j + 1) (by omega) using 1
      refine kc_eq rfl (by simp) ?_ ?_ ?_
      · simp [upd]
      · simp only [Function.update_idem, Function.update_self]
        congr 1
      · rw [hy, hc]; simp

/-- **The join runs** `2 |y| + |r| + 2` steps. -/
theorem join_runs (F : Fin (k + 2 + 1 + 1) → ℤ → Option Bool) (P : Fin (k + 2 + 1 + 1) → ℤ)
    (y r : List Bool) (p : ℕ) (out : List Bool) (hp : p + r.length = x.length) (hd : x.drop p = r)
    (hF : F (tW k) = tapeOfList y) (hP : P (tW k) = 0) :
    Runs (joinTM k) (kc (x := x) (some 0) ⟨p + 1, by omega⟩ F P out) (2 * y.length + r.length + 2)
      (kc (x := x) none ⟨x.length + 1, by omega⟩ F (Function.update P (tW k) (y.length : ℤ))
        (out ++ (MultiTapeTM.frame y ++ r))) := by
  convert join_emit F P y r p out hp hd hF y.length 0 (by omega) using 1
  · refine kc_eq rfl rfl rfl ?_ (by simp [emitted])
    rw [Nat.cast_zero, ← hP, Function.update_eq_self]

end Join


/-! ### The machine -/

/-- The tapes of the preparation: the `k + 1` tracks (the work tapes of the sub-machine and the
input buffer), the clock, the flag. -/
def eDf (k : ℕ) (j : Fin (k + 3)) : Fin (k + 2 + 1 + 1) :=
  if h : j.val < k + 1 then ⟨j.val, by omega⟩ else if j.val = k + 1 then tC k else tF k

theorem eDf_val (k : ℕ) (j : Fin (k + 3)) :
    (eDf k j).val = if j.val < k + 1 then j.val else if j.val = k + 1 then k + 3 else k + 1 := by
  unfold eDf; split_ifs <;> rfl

/-- The tapes of the preparation. -/
def eD (k : ℕ) : Fin (k + 3) ↪ Fin (k + 2 + 1 + 1) :=
  ⟨eDf k, by
    intro a b h
    have := congrArg Fin.val h
    rw [eDf_val, eDf_val] at this
    have ha := a.isLt; have hb := b.isLt
    ext; split_ifs at this <;> omega⟩

@[simp] theorem eD_val (k : ℕ) (j : Fin (k + 3)) :
    (eD k j).val = if j.val < k + 1 then j.val else if j.val = k + 1 then k + 3 else k + 1 :=
  eDf_val k j

/-- The tapes of the rewinding: the output buffer and the clock. -/
def eR (k : ℕ) : Fin 2 ↪ Fin (k + 2 + 1 + 1) :=
  ⟨fun j => ⟨k + 2 + j.val, by omega⟩, by
    intro a b h; have := congrArg Fin.val h; simp only at this; exact Fin.ext (by omega)⟩

@[simp] theorem eR_val (k : ℕ) (j : Fin 2) : (eR k j).val = k + 2 + j.val := rfl

variable (M : Machine)

/-- The state type of the composed machine. -/
abbrev OnFirstState : Type :=
  DigitPrep.DState M.tapes M.time ⊕
    (Fin 4 ⊕ (Clock.Control (Fin M.states) ⊕ (Fin 3 ⊕ Fin 4)))

/-- Phase 1: the clock of `M.time` cells and the flag. -/
def phD : MultiTapePTM (M.tapes + 2 + 1 + 1) Bool (DigitPrep.DState M.tapes M.time) (Fin 0) :=
  (DigitPrep.dprepTM M.tapes M.time).extendTapes (eD M.tapes)

/-- Phase 3: `M` under its clock, its input read from the buffer, its output written to the
output buffer. -/
def phA : MultiTapePTM (M.tapes + 2 + 1 + 1) Bool (Clock.Control (Fin M.states)) (Fin 0) :=
  M.machine.inputFromTape.outputToTape.withClock

/-- Phase 4: rewind the output buffer, consuming the rest of the clock. -/
def phR : MultiTapePTM (M.tapes + 2 + 1 + 1) Bool (Fin 3) (Fin 0) :=
  rewTM.extendTapes (eR M.tapes)

/-- The five phases: clock, split, `M`, rewind, join. -/
def onFirstPTM : MultiTapePTM (M.tapes + 2 + 1 + 1) Bool (OnFirstState M) (Fin 0) :=
  (phD M).seq ((splitTM M.tapes).seq ((phA M).seq ((phR M).seq (joinTM M.tapes))))

/-- The clock of the composed machine, for inputs at most `n` long. -/
noncomputable def onFirstTime (n : ℕ) : ℕ :=
  DigitPrep.dprepTime M.tapes M.time +
    ((3 * n + 3) + ((2 * M.time + 1) + ((M.time + 3) + (2 * M.time + n + 2))))

/-- **Run a machine on the first frame of the input, carrying the rest along.** On the input
`frame u ++ rest` (at most `n` long), `M.onFirst n` runs `M` on `u` under `M`'s clock and outputs
`frame w ++ rest`, `w` the output of `M`. -/
noncomputable def onFirst (n : ℕ) : Machine :=
  Machine.ofPTMOps (onFirstPTM M) (onFirstTime M n)


/-! ### The handoffs -/

/-- The tapes after the preparation: the clock and the flag, blank elsewhere. -/
def baseF (k T : ℕ) (i : Fin (k + 2 + 1 + 1)) : ℤ → Option Bool :=
  if i.val = k + 3 then clkTape T else if i.val = k + 1 then flagTape else fun _ => none

/-- The heads after the preparation. -/
def baseP (k T : ℕ) (i : Fin (k + 2 + 1 + 1)) : ℤ :=
  if i.val = k + 3 then 1 - (T : ℤ) else 0

theorem tapeOfList_nil' : tapeOfList ([] : List Bool) = fun _ => none := AndThen.tapeOfList_nil

/-- The end of the preparation is the start of the split. -/
theorem start_split (k T : ℕ) :
    Sequential.start (splitTM k)
        ((DigitPrep.dFin (x := x) k T T).embed (eD k) (fun _ _ => none) (fun _ => 0)) =
      kc (some 0) 1 (baseF k T) (baseP k T) [] := by
  refine Config.ext (Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl)
    (funext fun o => o.elim0)
  all_goals
    simp only [Sequential.start, Cfg.withState, kc]
    have hi := i.isLt
    by_cases h1 : i.val < k + 1
    · rw [show i = eD k ⟨i.val, by omega⟩ from Fin.ext (by simp [h1])]
      first
      | (rw [embed_workTapes_of _ _ _ _ rfl]
         simp [DigitPrep.dFin, DigitPrep.gc, DigitPrep.dF, baseF, h1, tapeOfList_nil']
         rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), ite_eq_right_iff.mpr (fun h => absurd h (by omega))])
      | (rw [embed_workTapePos_of _ _ _ _ rfl]
         simp [DigitPrep.dFin, DigitPrep.gc, DigitPrep.dP, baseP, h1]
         omega)
    · by_cases h2 : i.val = k + 1
      · rw [show i = eD k ⟨k + 2, by omega⟩ from Fin.ext (by simp; omega)]
        first
        | (rw [embed_workTapes_of _ _ _ _ rfl]
           simp [DigitPrep.dFin, DigitPrep.gc, DigitPrep.dF, baseF])
        | (rw [embed_workTapePos_of _ _ _ _ rfl]
           simp [DigitPrep.dFin, DigitPrep.gc, DigitPrep.dP, baseP])
      · by_cases h3 : i.val = k + 3
        · rw [show i = eD k ⟨k + 1, by omega⟩ from Fin.ext (by simp; omega)]
          first
          | (rw [embed_workTapes_of _ _ _ _ rfl]
             simp [DigitPrep.dFin, DigitPrep.gc, DigitPrep.dF, baseF])
          | (rw [embed_workTapePos_of _ _ _ _ rfl]
             simp [DigitPrep.dFin, DigitPrep.gc, DigitPrep.dP, baseP])
        · have hne : ∀ j, eD k j ≠ i := by
            intro j hj
            have hv := congrArg Fin.val hj
            have hj2 := j.isLt
            simp only [eD_val] at hv
            split_ifs at hv <;> omega
          first
          | (rw [embed_workTapes_of_not _ _ _ _ hne]; unfold baseF; simp only [h3, h2, ite_false])
          | (rw [embed_workTapePos_of_not _ _ _ _ hne]; unfold baseP; simp only [h3, ite_false])


theorem append_blank_eval (a b : ℤ → Option Bool) (j : Fin (k + 2)) :
    Fin.append (fun _ _ => none) ![a, b] j =
      if j.val < k then fun _ => none else if j.val = k then a else b := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [Fin.append_left]
  · rw [Fin.append_right]; fin_cases i <;> simp

theorem append_zero_eval (j : Fin (k + 2)) :
    Fin.append (fun _ => (0 : ℤ)) (fun _ => 0) j = 0 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- The start of the run of the sub-machine: `M` on `u`, its input read from the buffer, the
clock of `M.time` cells. -/
def a0 (u : List Bool) (pos : Fin (x.length + 2)) :
    Config (M.tapes + 2 + 1 + 1) Bool (Clock.Control (Fin M.states)) (Fin 0) x :=
  AuxiliaryTape.config (OutputToTape.config (InputFromTape.config true (M.machine.initialConfig u) x pos))
    (clkTape M.time) (1 - M.time) false

/-- The end of the run of the sub-machine, from a final configuration `f` of `M`. -/
def aF {u : List Bool} (pos : Fin (x.length + 2)) (f : Config M.tapes Bool (Fin M.states) (Fin 0) u) :
    Config (M.tapes + 2 + 1 + 1) Bool (Clock.Control (Fin M.states)) (Fin 0) x :=
  AuxiliaryTape.stopped (OutputToTape.config (InputFromTape.config true f x pos))
    (clkTape M.time) (1 - M.time + M.time)

/-- The end of the split is the start of the run of the sub-machine. -/
theorem start_A (u rest : List Bool) (hx : x = MultiTapeTM.frame u ++ rest) :
    Sequential.start (phA M)
        (splitEnd (k := M.tapes) (baseF M.tapes M.time) (baseP M.tapes M.time) [] u rest hx) =
      a0 M u ⟨2 * u.length + 2, by rw [hx, List.length_append, Tape.Prog.length_frame]; omega⟩ := by
  refine Config.ext (Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl)
    (funext fun o => o.elim0)
  all_goals
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) i
    all_goals
      try have hj := j.isLt
      simp [append_blank_eval, append_zero_eval, Sequential.start, Cfg.withState, kc, splitEnd, a0, AuxiliaryTape.config,
        OutputToTape.config, MultiTapeTM.outCfg, InputFromTape.config, MultiTapeTM.inCfg,
        MultiTapeMachine.initialConfig, baseF, baseP, tU, Function.update_apply, Fin.ext_iff,
        tapeOfList_nil', flagTape]
      try (split_ifs <;> first | rfl | omega)
      try (intro h; omega)


/-- **The run of the sub-machine**: the law of `M` on `u` after `M.time` steps, in exactly
`2 M.time + 1` steps. -/
theorem law_A (u : List Bool) (pos : Fin (x.length + 2)) :
    law (phA M) (2 * M.time + 1) (a0 M u pos) =
      (law M.machine M.time (M.machine.initialConfig u)).map (aF M pos) := by
  rw [a0, phA, law_withClock _ _ _ _ _ (AndThen.clk_budget M.time) (AndThen.clk_stop M.time),
    law_outputToTape, law_inputFromTape, PMF.map_comp, PMF.map_comp]
  rfl

theorem exact_A (u : List Bool) (pos : Fin (x.length + 2)) :
    Exact (phA M) (a0 M u pos) (2 * M.time + 1) :=
  exact_withClock _ _ _ _ _ (AndThen.clk_budget M.time) (AndThen.clk_stop M.time)

/-- The end of the run of the sub-machine is the start of the rewinding. -/
theorem start_R {u : List Bool} (pos : Fin (x.length + 2))
    (f : Config M.tapes Bool (Fin M.states) (Fin 0) u) :
    Sequential.start (phR M) (aF M pos f) =
      (rewInit M.time f.tapes.output pos []).embed (eR M.tapes) (aF M pos f).tapes.workTapes
        (aF M pos f).tapes.workTapePos := by
  refine embed_eq _ _ _ rfl rfl rfl (fun j => ?_) (fun j => ?_)
  all_goals
    fin_cases j
    · rw [show eR M.tapes ((fun i => i) ⟨0, by omega⟩) = Fin.castSucc (Fin.last _) from
        Fin.ext (by simp)]
      simp [Sequential.start, Cfg.withState, aF, AuxiliaryTape.stopped, OutputToTape.config,
        MultiTapeTM.outCfg, InputFromTape.config, MultiTapeTM.inCfg, rewInit, pc]
    · rw [show eR M.tapes ((fun i => i) ⟨1, by omega⟩) = Fin.last _ from Fin.ext (by simp)]
      simp [Sequential.start, Cfg.withState, aF, AuxiliaryTape.stopped, rewInit, pc]

theorem start_eq_kc {S S' : Type} (N : MultiTapePTM (k + 2 + 1 + 1) Bool S' (Fin 0))
    (c : Config (k + 2 + 1 + 1) Bool S (Fin 0) x) :
    Sequential.start N c =
      kc (some N.initial) c.tapes.inputPos c.tapes.workTapes c.tapes.workTapePos c.tapes.output :=
  Config.ext rfl (funext fun o => o.elim0)

/-- A run of exactly `t` steps, observed after `t' ≥ t` steps. -/
theorem law_of_runs {S : Type} {N : MultiTapePTM (k + 2 + 1 + 1) Bool S (Fin 0)}
    {c c' : Config (k + 2 + 1 + 1) Bool S (Fin 0) x} {t t' : ℕ} (h : Runs N c t c') (ht : t ≤ t') :
    law N t' c = PMF.pure c' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [law_add, h.2, PMF.pure_bind]
  exact law_halted _ _ _ (h.1.2 c' (by rw [h.2]; simp))

/-- **The rewinding and the join**, from the end of the run of the sub-machine. -/
theorem law_RJ (u rest : List Bool) (hx : x = MultiTapeTM.frame u ++ rest)
    (f : Config M.tapes Bool (Fin M.states) (Fin 0) u) (hf : f.tapes.output.length ≤ M.time)
    (Jb : ℕ) (hJb : 2 * M.time + rest.length + 2 ≤ Jb) :
    (law ((phR M).seq (joinTM M.tapes)) ((M.time + 3) + Jb)
        (Sequential.start ((phR M).seq (joinTM M.tapes))
          (aF (x := x) M ⟨2 * u.length + 2, by
            rw [hx, List.length_append, Tape.Prog.length_frame]; omega⟩ f))).map (fun c => c.tapes.output) =
      PMF.pure (MultiTapeTM.frame f.tapes.output ++ rest) := by
  have hxl : x.length = 2 * u.length + 1 + rest.length := by
    rw [hx, List.length_append, Tape.Prog.length_frame]
  set pos : Fin (x.length + 2) := ⟨2 * u.length + 2, by omega⟩ with hpos
  set y := f.tapes.output with hy
  have hR : Runs (phR M) ((rewInit M.time y pos []).embed (eR M.tapes) (aF M pos f).tapes.workTapes
      (aF M pos f).tapes.workTapePos) (M.time + 3)
      ((rewFin M.time y pos []).embed (eR M.tapes) (aF M pos f).tapes.workTapes
        (aF M pos f).tapes.workTapePos) :=
    runs_extendTapes _ _ _ (runs_rew _ _ _ _ hf)
  rw [start_seq, start_R, law_seq_exact _ _ _ _ _ hR.1, hR.2, PMF.pure_bind, start_eq_kc]
  set c := (rewFin M.time y pos []).embed (eR M.tapes) (aF M pos f).tapes.workTapes
    (aF M pos f).tapes.workTapePos with hc
  have hW : c.tapes.workTapes (tW M.tapes) = tapeOfList y := by
    rw [hc, show tW M.tapes = eR M.tapes 0 from Fin.ext rfl, embed_workTapes_of _ _ _ _ rfl]
    simp [rewFin, pc]
  have hWp : c.tapes.workTapePos (tW M.tapes) = 0 := by
    rw [hc, show tW M.tapes = eR M.tapes 0 from Fin.ext rfl, embed_workTapePos_of _ _ _ _ rfl]
    simp [rewFin, pc]
  have hip : c.tapes.inputPos = ⟨(2 * u.length + 1) + 1, by omega⟩ := rfl
  have hout : c.tapes.output = [] := rfl
  have hJ := join_runs (x := x) (k := M.tapes) c.tapes.workTapes c.tapes.workTapePos y rest
    (2 * u.length + 1) [] (by omega) (by rw [hx]; exact frame_drop u rest) hW hWp
  rw [hip, hout, show (joinTM M.tapes).initial = (0 : Fin 4) from rfl, law_of_runs hJ (by omega),
    PMF.pure_map, PMF.pure_map]
  rfl


/-- **The output law of `onFirst`**, for an input `x = frame u ++ rest` at most `n` long. -/
theorem run_onFirst_of (n : ℕ) (u rest : List Bool) (hx : x = MultiTapeTM.frame u ++ rest)
    (hn : x.length ≤ n) :
    (onFirst M n).run x = (M.run u).map (fun w => MultiTapeTM.frame w ++ rest) := by
  have hxl : x.length = 2 * u.length + 1 + rest.length := by
    rw [hx, List.length_append, Tape.Prog.length_frame]
  have hinit : (onFirstPTM M).initialConfig x =
      Sequential.left ((splitTM M.tapes).seq ((phA M).seq ((phR M).seq (joinTM M.tapes))))
        ((phD M).initialConfig x) :=
    Config.ext rfl (funext fun o => o.elim0)
  have hrunsD : Runs (phD M) ((phD M).initialConfig x) (DigitPrep.dprepTime M.tapes M.time)
      ((DigitPrep.dFin (x := x) M.tapes M.time M.time).embed (eD M.tapes) (fun _ _ => none)
        (fun _ => 0)) := by
    rw [phD, MultiTapeMachine.initialConfig_extendTapes]
    exact runs_extendTapes _ _ _ (DigitPrep.runs_dprep _ _ x)
  have hrunsS := split_runs (baseF M.tapes M.time) (baseP M.tapes M.time) [] u rest hx
    (by funext z; simp [baseF, tU]) (by simp [baseP, tU])
  rw [onFirst, Machine.run_ofPTMOps', hinit, onFirstTime, onFirstPTM,
    law_seq_exact _ _ _ _ _ hrunsD.1, hrunsD.2, PMF.pure_bind, start_seq, start_split,
    show (3 * n + 3) + ((2 * M.time + 1) + ((M.time + 3) + (2 * M.time + n + 2))) =
      (3 * u.length + 3) + ((2 * M.time + 1) + ((M.time + 3) +
        (3 * (n - u.length) + 2 * M.time + n + 2))) by omega,
    law_seq_exact _ _ _ _ _ hrunsS.1, hrunsS.2, PMF.pure_bind, start_seq, start_A M u rest hx,
    law_seq_exact _ _ _ _ _ (exact_A M u _), law_A, PMF.bind_map, PMF.map_comp, PMF.map_comp,
    PMF.map_bind, Machine.run_eq_law M, PMF.map_comp, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro f hf
  have hlen := Compose.length_output_of_mem_law _ _ _ _ hf
  simp only [Function.comp_apply, PMF.map_comp]
  rw [← law_RJ M u rest hx f (by simpa [MultiTapeMachine.initialConfig] using hlen)
    (3 * (n - u.length) + 2 * M.time + n + 2) (by omega)]
  rfl

/-- **The output law of `onFirst`**: on `frame u ++ rest`, at most `n` long, `M.onFirst n` outputs
`frame w ++ rest` for `w` drawn from `M.run u`. -/
theorem run_onFirst (n : ℕ) (u rest : List Bool)
    (hn : (MultiTapeTM.frame u ++ rest).length ≤ n) :
    (onFirst M n).run (MultiTapeTM.frame u ++ rest) =
      (M.run u).map (fun w => MultiTapeTM.frame w ++ rest) :=
  run_onFirst_of M n u rest rfl hn


/-! ### Cost -/

theorem states_onFirst (n : ℕ) :
    (onFirst M n).states = (Inline.clockDigits M.tapes M.time).length + 2 * M.states + 19 := by
  simp only [onFirst, Machine.states_ofPTMOps, OnFirstState, Clock.Control, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_option, Fintype.card_bool, Fintype.card_fin,
    Inline.LStep.card]
  ring

@[simp] theorem tapes_onFirst (n : ℕ) : (onFirst M n).tapes = M.tapes + 2 + 1 + 1 := rfl

theorem time_onFirst_le (n : ℕ) : (onFirst M n).time ≤ 13 * M.time + 4 * n + 15 := by
  have h1 := DigitPrep.dprepTime_le M.tapes M.time
  have h2 := SigabaNeo.clockDigits_length_le_size M.tapes M.time
  have h3 := SigabaNeo.size_le_self' M.time
  simp only [onFirst, Machine.time_ofPTMOps, onFirstTime]
  omega

theorem descLen_onFirst_le (n : ℕ) : (onFirst M n).descLen ≤ 15921360 * M.cost := by
  have hcore := M.digit_core
  have hs := M.one_le_states
  rw [Machine.descLen_eq, states_onFirst, tapes_onFirst]
  generalize (Inline.clockDigits M.tapes M.time).length = h at *
  generalize M.cost = X at *
  generalize M.states = s at *
  generalize M.tapes = k at *
  set V := s + h with hV
  set u := k + 1 + Nat.size s + h with hu
  have hS : h + 2 * s + 19 ≤ 21 * V := by omega
  have hsizeV : Nat.size V ≤ Nat.size s + h + 1 := by
    have e1 := SigabaNeo.size_add_le' s h
    rw [← hV] at e1
    have := SigabaNeo.size_le_self' h
    omega
  have hsizeS : Nat.size (h + 2 * s + 19) ≤ 5 + Nat.size V := by
    have e1 := Nat.size_le_size hS
    have e3 := Compose.size_mul_le 21 V
    have h20 : Nat.size 21 = 5 := by decide
    omega
  have hE : 4 + 4 * (k + 2 + 1 + 1) + Nat.size (h + 2 * s + 19) ≤ 26 * u := by omega
  calc 6 * (h + 2 * s + 19) * 3 ^ (k + 2 + 1 + 1) *
        (4 + 4 * (k + 2 + 1 + 1) + Nat.size (h + 2 * s + 19))
      ≤ 6 * (21 * V) * 3 ^ (k + 2 + 1 + 1) * (26 * u) := by gcongr
    _ = 265356 * (3 ^ k * V * u) := by rw [pow_add, pow_add, pow_add]; ring
    _ ≤ 265356 * (60 * X) := by gcongr
    _ = 15921360 * X := by ring

/-- The cost factor of `onFirst` for inputs at most `n` long. -/
def onFirstFactor (n : ℕ) : ℕ := 4 * n + 15921400

/-- **The cost of `onFirst`**: linear in the cost of `M`, with a factor depending only on the
bound `n` on the input length. -/
theorem cost_onFirst_le (n : ℕ) : (onFirst M n).cost ≤ onFirstFactor n * M.cost := by
  have ht := time_onFirst_le M n
  have hd := descLen_onFirst_le M n
  have h1 := M.one_le_cost
  have hT := M.time_le_cost
  rw [Machine.cost, onFirstFactor]
  have e : (4 * n + 15921400) * M.cost = 4 * n * M.cost + 15921400 * M.cost := by ring
  have e2 : 4 * n ≤ 4 * n * M.cost := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-! ### Determinism -/

/-- The transitions of a closed fair-coin machine ignore the coin. -/
def CoinFree {k : ℕ} {S : Type} (m : MultiTapePTM k Bool S (Fin 0)) : Prop :=
  ∀ q a w o, m.tr q a w o true = m.tr q a w o false

theorem CoinFree.seq {k : ℕ} {S₁ S₂ : Type} {m₁ : MultiTapePTM k Bool S₁ (Fin 0)}
    {m₂ : MultiTapePTM k Bool S₂ (Fin 0)} (h₁ : CoinFree m₁) (h₂ : CoinFree m₂) :
    CoinFree (m₁.seq m₂) := by
  intro q a w o
  rcases q with q | q
  · show Sequential.leftAction _ (m₁.tr q a w o true) = Sequential.leftAction _ (m₁.tr q a w o false)
    rw [h₁]
  · show Sequential.rightAction (m₂.tr q a w o true) = Sequential.rightAction (m₂.tr q a w o false)
    rw [h₂]

theorem CoinFree.extendTapes {k k' : ℕ} {S : Type} {m : MultiTapePTM k Bool S (Fin 0)}
    (h : CoinFree m) (e : Fin k ↪ Fin k') : CoinFree (m.extendTapes e) := by
  intro q a w o
  show Action.extendTapes e (m.tr q a _ o true) = Action.extendTapes e (m.tr q a _ o false)
  rw [h]

theorem CoinFree.outputToTape {k : ℕ} {S : Type} {m : MultiTapePTM k Bool S (Fin 0)}
    (h : CoinFree m) : CoinFree (MultiTapeMachine.outputToTape m) := by
  intro q a w o
  show OutputToTape.instruction (m.tr q a (fun i => w i.castSucc) o true) =
    OutputToTape.instruction (m.tr q a (fun i => w i.castSucc) o false)
  rw [h]

theorem CoinFree.inputFromTape {k : ℕ} {S : Type} {m : MultiTapePTM k Bool S (Fin 0)}
    (h : CoinFree m) : CoinFree (MultiTapeMachine.inputFromTape m) := by
  intro q a w o
  show InputFromTape.instruction (w (Fin.natAdd k 0)) (w (Fin.natAdd k 1))
      (m.tr q (w (Fin.natAdd k 0)) (fun i => w (i.castAdd 2)) o true) =
    InputFromTape.instruction (w (Fin.natAdd k 0)) (w (Fin.natAdd k 1))
      (m.tr q (w (Fin.natAdd k 0)) (fun i => w (i.castAdd 2)) o false)
  rw [h]

theorem CoinFree.withClock {k : ℕ} {S : Type} {m : MultiTapePTM k Bool S (Fin 0)}
    (h : CoinFree m) : CoinFree m.withClock := by
  intro q a w o
  rcases q with ⟨b, _ | st⟩
  · simp only [MultiTapePTM.withClock, MultiTapeMachine.withClock_tr]
    split_ifs <;> rfl
  · simp only [MultiTapePTM.withClock, MultiTapeMachine.withClock_tr]
    split_ifs
    · rfl
    · show Clock.liftInstruction (m.tr st a (fun i => w i.castSucc) o true) =
        Clock.liftInstruction (m.tr st a (fun i => w i.castSucc) o false)
      rw [h]
    · rfl

theorem coinFree_of_machine (M : Machine) (h : M.Deterministic) : CoinFree M.machine := h

theorem deterministic_ofPTMOps {k : ℕ} {S : Type} [Fintype S] {m : MultiTapePTM k Bool S (Fin 0)}
    (h : CoinFree m) (time : ℕ) : (Machine.ofPTMOps m time).Deterministic := by
  intro q a w o
  exact congrArg (fun act => Action.mapState (Fintype.equivFin S) act)
    (h ((Fintype.equivFin S).symm q) a w o)

/-- **`onFirst` of a deterministic machine is deterministic.** -/
theorem deterministic_onFirst (h : M.Deterministic) (n : ℕ) : (onFirst M n).Deterministic := by
  refine deterministic_ofPTMOps ?_ _
  refine CoinFree.seq ?_ (CoinFree.seq ?_ (CoinFree.seq ?_ (CoinFree.seq ?_ ?_)))
  · exact CoinFree.extendTapes (fun _ _ _ _ => rfl) _
  · exact fun _ _ _ _ => rfl
  · exact ((coinFree_of_machine M h).inputFromTape.outputToTape).withClock
  · exact CoinFree.extendTapes (fun _ _ _ _ => rfl) _
  · exact fun _ _ _ _ => rfl

/-- **`andThenLin` of deterministic machines is deterministic.** -/
theorem deterministic_andThenLin (M₁ M₂ : Machine) (h₁ : M₁.Deterministic)
    (h₂ : M₂.Deterministic) : (M₁.andThenLin M₂).Deterministic := by
  refine deterministic_ofPTMOps ?_ _
  refine CoinFree.seq ?_ (CoinFree.seq ?_ (CoinFree.seq ?_ ?_))
  · exact CoinFree.extendTapes (fun _ _ _ _ => rfl) _
  · exact CoinFree.extendTapes ((coinFree_of_machine M₁ h₁).outputToTape.withClock) _
  · exact CoinFree.extendTapes (fun _ _ _ _ => rfl) _
  · exact CoinFree.extendTapes ((coinFree_of_machine M₂ h₂).inputFromTape) _


/-! ### Carry-along composition -/

/-- **Carry-along composition**: the preparation `P` (whose output is `frame u ++ rest`), then `M`
on `u` with `rest` carried along (`onFirst`, for intermediate words at most `n` long), then the
post-processing `Q` on `frame w ++ rest`, `w` the output of `M`. -/
noncomputable def carry (P M Q : Machine) (n : ℕ) : Machine :=
  P.andThenLin ((onFirst M n).andThenLin Q)

/-- The output law of a carry-along composition, stage by stage. -/
theorem run_carry (P M Q : Machine) (n : ℕ) (x : List Bool) :
    (carry P M Q n).run x = (P.run x).bind (fun y => ((onFirst M n).run y).bind Q.run) := by
  rw [carry, Machine.run_andThenLin]
  congr 1; funext y; rw [Machine.run_andThenLin]

/-- **The output law of a carry-along composition**: if `P` outputs `frame u ++ rest` on `x`
(with probability `1`), the composition outputs `Q` on `frame w ++ rest` for `w ← M(u)`. -/
theorem run_carry_of (P M Q : Machine) (n : ℕ) (x u rest : List Bool)
    (hP : P.run x = PMF.pure (MultiTapeTM.frame u ++ rest))
    (hn : (MultiTapeTM.frame u ++ rest).length ≤ n) :
    (carry P M Q n).run x = (M.run u).bind (fun w => Q.run (MultiTapeTM.frame w ++ rest)) := by
  rw [run_carry, hP, PMF.pure_bind, run_onFirst M n u rest hn, PMF.bind_map]
  rfl

/-- The same for tuples: if `P` outputs `encodeTuple (u :: vs)`, the composition outputs `Q` on
`encodeTuple (w :: vs)` for `w ← M(u)`. -/
theorem run_carry_tuple (P M Q : Machine) (n : ℕ) (x u : List Bool) (vs : List (List Bool))
    (hP : P.run x = PMF.pure (encodeTuple (u :: vs))) (hn : (encodeTuple (u :: vs)).length ≤ n) :
    (carry P M Q n).run x = (M.run u).bind (fun w => Q.run (encodeTuple (w :: vs))) :=
  run_carry_of P M Q n x u (encodeTuple vs) hP hn

/-- The cost factor of a carry-along composition: depends on `P`, `Q` and `n` only. -/
def carryFactor (P Q : Machine) (n : ℕ) : ℕ := 250000000000 * P.cost * Q.cost * onFirstFactor n

/-- **The cost of a carry-along composition**: linear in the cost of the carried machine `M`. -/
theorem cost_carry_le (P M Q : Machine) (n : ℕ) :
    (carry P M Q n).cost ≤ carryFactor P Q n * M.cost := by
  have h1 := Machine.cost_andThenLin_le_mul P ((onFirst M n).andThenLin Q)
  have h2 := Machine.cost_andThenLin_le_mul (onFirst M n) Q
  have h3 := cost_onFirst_le M n
  calc (carry P M Q n).cost ≤ 500000 * P.cost * ((onFirst M n).andThenLin Q).cost := h1
    _ ≤ 500000 * P.cost * (500000 * (onFirst M n).cost * Q.cost) := by gcongr
    _ ≤ 500000 * P.cost * (500000 * (onFirstFactor n * M.cost) * Q.cost) := by gcongr
    _ = carryFactor P Q n * M.cost := by unfold carryFactor; ring

/-- A carry-along composition of deterministic machines is deterministic. -/
theorem deterministic_carry (P M Q : Machine) (n : ℕ) (hP : P.Deterministic)
    (hM : M.Deterministic) (hQ : Q.Deterministic) : (carry P M Q n).Deterministic :=
  deterministic_andThenLin _ _ hP (deterministic_andThenLin _ _ (deterministic_onFirst M hM n) hQ)

end Foundations.Carry
