import Definitions.Def_Foundations_QFetch

/-!
# Submitting the own input on a new channel, then running a machine on it

A generic machine transformer used by reductions that inline an adversary with forwarding handlers
(`Def_Foundations_InlineForward`) but whose handlers need the adversary's **input** (e.g. the
verification key in the simulator wrapper of Schnorr identification, Boneh–Shoup v0.6,
Theorem 19.3, p. 761): the handler state of `InlineFwd.fwdMachine` starts at a fixed word, so the
input has to be handed to the handlers by a query.

`submit A N : Machine (ops + 1)` first writes its whole input `x` on the query buffer of the new
(last) channel and submits it, rewinds the input head, and then runs `A` on the same input, `A`'s
channels being the first `ops` channels. Its clock is `2 N + 3 + A.time`, so it runs `A` with
exactly `A`'s clock on every input of length `N`.

## The machine (`subPTM M`)

The work tapes are those of `A`; the states are `Fin 3 ⊕ SA`:

1. `inl 0` (copy): reading `some b` under the input head, append `b` to the last channel's buffer
   and move right; reading the blank after the input, submit the buffer (`|x| + 1` steps);
2. `inl 1`: move left once; `inl 2` (rewind): move left while reading input symbols; on the blank
   cell `0` move right and enter `A`'s initial state (`|x| + 2` steps);
3. `inr q`: `A`'s instruction (`QFetch.relab`: channels relabelled to the first `ops` ones).

## Main results

* `runWith_submit`: for `x.length = N`,
  `(submit A N).runWith O x s = (O (last, x) s).bind fun r =>
    A.runWith (fun q => O (q.1.castSucc, q.2)) x r.2`;
* `cost_submit_le`: `cost (submit A N) ≤ subFactor N · cost A` with `subFactor N = 2 N + 39`.
-/

set_option linter.unusedSectionVars false

namespace Foundations.InSubmit

open SigabaNeo Cslib Turing Foundations.QFetch

variable {k ops : ℕ} {SA : Type}

/-- The states of the submitting machine. -/
abbrev SState (SA : Type) : Type := Fin 3 ⊕ SA

/-- An instruction moving only the input head. -/
def mvA (d : SignType) (q : Option (SState SA)) : Turing.Action k Bool (SState SA) :=
  ⟨d, fun _ => (none, 0), none, q⟩

/-- The transitions. -/
def subTr (M : MultiTapePTM k Bool SA (Fin ops)) :
    SState SA → Option Bool → (Fin k → Option Bool) → (Fin (ops + 1) → Option Bool) →
      Bool → MultiTapeMachine.Action k Bool (SState SA) (Fin (ops + 1))
  | .inl i, inp, _, _, _ =>
    if i = 0 then
      (match inp with
        | some b => .step (mvA 1 (some (.inl 0))) (liftL (some b) (fun _ => none)) (fun _ => 0)
        | none => .query (Fin.last ops) (.inl 1))
    else if i = 1 then .step (mvA (-1) (some (.inl 2))) (liftL none (fun _ => none)) (fun _ => 0)
    else
      (match inp with
        | some _ => .step (mvA (-1) (some (.inl 2))) (liftL none (fun _ => none)) (fun _ => 0)
        | none => .step (mvA 1 (some (.inr M.initial))) (liftL none (fun _ => none)) (fun _ => 0))
  | .inr q, inp, work, ans, bit => relab Sum.inr (M.tr q inp work (fun o => ans o.castSucc) bit)

/-- **The submitting machine.** -/
def subPTM (M : MultiTapePTM k Bool SA (Fin ops)) : MultiTapePTM k Bool (SState SA) (Fin (ops + 1)) where
  initial := .inl 0
  tr q inp work ans := fun bit => subTr M q inp work ans bit

/-- A configuration of the prefix: state `q`, input head at `pos`, blank work tapes, the last
channel in the state `chL`, the other channels empty. -/
def cP {x : List Bool} (q : SState SA) (pos : Fin (x.length + 2))
    (chL : MultiTapeMachine.Channel Bool) :
    MultiTapeMachine.Config k Bool (SState SA) (Fin (ops + 1)) x :=
  ⟨⟨some q, pos, fun _ _ => none, fun _ => 0, []⟩, liftL chL (fun _ => {})⟩

theorem cP_step {x : List Bool} (q q' : SState SA) (pos : Fin (x.length + 2))
    (chL : MultiTapeMachine.Channel Bool) (d : SignType) (b : Option Bool) :
    (cP (k := k) (ops := ops) q pos chL).step (mvA d (some q')) (liftL b (fun _ => none))
        (fun _ => 0) =
      cP q' (moveInputPos pos d) ⟨chL.queryBuffer ++ b.toList, chL.answer, chL.answerPos⟩ := by
  refine MultiTapeMachine.Config.ext ?_ ?_
  · refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext j z
      simp [cP, mvA, MultiTapeMachine.Config.step, Turing.Action.apply]
    · funext j
      simp [cP, mvA, MultiTapeMachine.Config.step, Turing.Action.apply]
  · funext o
    refine Fin.lastCases ?_ (fun o => ?_) o
    · simp [cP, MultiTapeMachine.Config.step]
    · simp [cP, MultiTapeMachine.Config.step]

theorem ch_none (chL : MultiTapeMachine.Channel Bool) :
    (⟨chL.queryBuffer ++ (none : Option Bool).toList, chL.answer, chL.answerPos⟩ :
      MultiTapeMachine.Channel Bool) = chL := by
  cases chL; simp

theorem inputSymbol_cP {x : List Bool} (q : SState SA) (pos : Fin (x.length + 2))
    (chL : MultiTapeMachine.Channel Bool) :
    (cP (k := k) (ops := ops) q pos chL).tapes.inputSymbol = inputAt x pos.val :=
  Cfg.inputSymbol_eq_inputAt _

variable (M : MultiTapePTM k Bool SA (Fin ops)) {σ : Type}
  (O : Fin (ops + 1) × List Bool → StateT σ PMF (List Bool)) {x : List Bool}

/-- **The copy phase**: from position `i + 1` with `x[0..i)` in the buffer, `|x| − i` writes and
the query. -/
theorem law_copy (s : σ) (rest : ℕ) : ∀ d i, i + d = x.length → ∀ (hi : i + 1 < x.length + 2),
    ProbOracleComp.runWith O ((subPTM M).runOracleConfigFrom (d + 1 + rest)
      (cP (x := x) (.inl 0) ⟨i + 1, hi⟩ ⟨x.take i, [], 0⟩)) s =
    (O (Fin.last ops, x) s).bind fun r =>
      ProbOracleComp.runWith O ((subPTM M).runOracleConfigFrom rest
        (cP (x := x) (.inl 1) ⟨x.length + 1, by omega⟩ ⟨[], r.1, 0⟩)) r.2 := by
  intro d
  induction d with
  | zero =>
    intro i h hi
    obtain rfl : i = x.length := by omega
    rw [show 0 + 1 + rest = rest + 1 by omega, law_succ_live _ _ _ _ _ rfl]
    have htr : ∀ bit, (subPTM M).tr (.inl 0)
        (cP (k := k) (ops := ops) (SA := SA) (x := x) (.inl 0) ⟨x.length + 1, hi⟩ ⟨x.take x.length, [], 0⟩).tapes.inputSymbol
        (cP (k := k) (ops := ops) (SA := SA) (x := x) (.inl 0) ⟨x.length + 1, hi⟩ ⟨x.take x.length, [], 0⟩).tapes.workTapeSymbols
        (cP (k := k) (ops := ops) (SA := SA) (x := x) (.inl 0) ⟨x.length + 1, hi⟩ ⟨x.take x.length, [], 0⟩).answerSymbols bit =
        .query (Fin.last ops) (.inl 1) := by
      intro bit
      rw [inputSymbol_cP]
      simp [subPTM, subTr, inputAt]
    simp only [htr, stepLaw]
    rw [PMF.bind_const]
    have hb : ((cP (k := k) (ops := ops) (SA := SA) (x := x) (.inl 0) ⟨x.length + 1, hi⟩
        ⟨x.take x.length, [], 0⟩).channels (Fin.last ops)).queryBuffer = x := by
      simp [cP]
    rw [hb]
    congr 1
    funext r
    congr 2
    refine MultiTapeMachine.Config.ext rfl ?_
    funext o
    refine Fin.lastCases ?_ (fun o => ?_) o
    · simp [cP, MultiTapeMachine.Config.receive]
    · have : o.castSucc ≠ Fin.last ops := (Fin.castSucc_lt_last o).ne
      simp [cP, MultiTapeMachine.Config.receive, Function.update_of_ne this]
  | succ d ih =>
    intro i h hi
    have hix : i < x.length := by omega
    rw [show d + 1 + 1 + rest = (d + 1 + rest) + 1 by omega]
    rw [law_succ_det (q := .inl 0) (action := mvA 1 (some (.inl 0)))
      (symbol := liftL (some x[i]) (fun _ => none)) (move := fun _ => 0)]
    · rw [cP_step]
      have hpos : moveInputPos (⟨i + 1, hi⟩ : Fin (x.length + 2)) 1 = ⟨i + 1 + 1, by omega⟩ :=
        moveInputPos_pos_of_ne_right _ (by simp; omega)
      rw [hpos]
      have e : (⟨x.take i ++ (some x[i]).toList, [], 0⟩ : MultiTapeMachine.Channel Bool) =
          ⟨x.take (i + 1), [], 0⟩ := by
        rw [List.take_succ_eq_append_getElem hix]; rfl
      rw [e]
      exact ih (i + 1) (by omega) (by omega)
    · rfl
    · intro bit
      rw [inputSymbol_cP]
      have : inputAt x (i + 1) = some x[i] := by simp [inputAt, hix]
      simp only [this]
      rfl

/-- **The rewind phase**: from position `j` in state `inl 2`, `j + 1` steps to `A`'s start. -/
theorem law_rewind (s : σ) (chL : MultiTapeMachine.Channel Bool) (rest : ℕ) :
    ∀ j (hj : j < x.length + 1),
      ProbOracleComp.runWith O ((subPTM M).runOracleConfigFrom (j + 1 + rest)
        (cP (x := x) (.inl 2) ⟨j, by omega⟩ chL)) s =
      ProbOracleComp.runWith O ((subPTM M).runOracleConfigFrom rest
        (cP (x := x) (.inr M.initial) ⟨1, by omega⟩ chL)) s := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [show 0 + 1 + rest = rest + 1 by omega]
    rw [law_succ_det (q := .inl 2) (action := mvA 1 (some (.inr M.initial)))
      (symbol := liftL none (fun _ => none)) (move := fun _ => 0)]
    · rw [cP_step]
      have hpos : moveInputPos (⟨0, by omega⟩ : Fin (x.length + 2)) 1 = ⟨1, by omega⟩ :=
        moveInputPos_pos_of_ne_right _ (by simp)
      rw [hpos, ch_none]
    · rfl
    · intro bit
      rw [inputSymbol_cP]
      simp [subPTM, subTr, inputAt]
  | succ j ih =>
    intro hj
    rw [show j + 1 + 1 + rest = (j + 1 + rest) + 1 by omega]
    rw [law_succ_det (q := .inl 2) (action := mvA (-1) (some (.inl 2)))
      (symbol := liftL none (fun _ => none)) (move := fun _ => 0)]
    · rw [cP_step]
      have hpos : moveInputPos (⟨j + 1, by omega⟩ : Fin (x.length + 2)) (-1) = ⟨j, by omega⟩ :=
        moveInputPos_neg_of_ne_left _ (by simp [Fin.ext_iff])
      rw [hpos, ch_none]
      exact ih (by omega)
    · rfl
    · intro bit
      rw [inputSymbol_cP]
      have : inputAt x (j + 1) = some x[j] := by simp [inputAt, show j < x.length by omega]
      rw [this]
      rfl

/-- **The prefix**: `2 |x| + 3` steps, the query of the input on the last channel. -/
theorem law_prefix (s : σ) (rest : ℕ) :
    ProbOracleComp.runWith O ((subPTM M).runOracleConfigFrom (2 * x.length + 3 + rest)
      ((subPTM M).initialConfig x)) s =
    (O (Fin.last ops, x) s).bind fun r =>
      ProbOracleComp.runWith O ((subPTM M).runOracleConfigFrom rest
        (embC Sum.inr ⟨[], r.1, 0⟩ (M.initialConfig x))) r.2 := by
  have h0 : (subPTM M).initialConfig x = cP (.inl 0) ⟨0 + 1, by omega⟩ ⟨x.take 0, [], 0⟩ := by
    refine MultiTapeMachine.Config.ext rfl ?_
    funext o
    refine Fin.lastCases ?_ (fun o => ?_) o <;> simp [cP, MultiTapeMachine.initialConfig]
  rw [h0, show 2 * x.length + 3 + rest = x.length + 1 + (1 + (x.length + 1 + rest)) by omega,
    law_copy M O s _ x.length 0 (by omega) (by omega)]
  congr 1
  funext r
  rw [show 1 + (x.length + 1 + rest) = (x.length + 1 + rest) + 1 by omega]
  rw [law_succ_det (q := .inl 1) (action := mvA (-1) (some (.inl 2)))
    (symbol := liftL none (fun _ => none)) (move := fun _ => 0) _ _ _ _ _ rfl (fun bit => rfl)]
  rw [cP_step]
  have hpos : moveInputPos (⟨x.length + 1, by omega⟩ : Fin (x.length + 2)) (-1) =
      ⟨x.length, by omega⟩ := moveInputPos_neg_of_ne_left _ (by simp [Fin.ext_iff])
  rw [hpos]
  have e : (⟨[] ++ (none : Option Bool).toList, r.1, 0⟩ : MultiTapeMachine.Channel Bool) =
      ⟨[], r.1, 0⟩ := by simp
  rw [e, law_rewind M O r.2 _ rest x.length (by omega)]
  congr 2

/-- The clock of the submitting machine for inputs of length `N`. -/
def subTime (N T : ℕ) : ℕ := 2 * N + 3 + T

/-- **The submitting machine** of `A` for inputs of length `N`. -/
noncomputable def submit (A : Machine ops) (N : ℕ) : Machine (ops + 1) :=
  Machine.ofPTMOps (subPTM A.machine) (subTime N A.time)

/-- **The law of the submitting machine** on inputs of length `N`. -/
theorem runWith_submit (A : Machine ops) (N : ℕ) {σ : Type}
    (O : Fin (ops + 1) × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (hx : x.length = N)
    (s : σ) :
    (submit A N).runWith O x s =
      (O (Fin.last ops, x) s).bind fun r =>
        A.runWith (fun q => O (q.1.castSucc, q.2)) x r.2 := by
  subst hx
  rw [submit, Machine.runWith_ofPTMOps, MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map,
    subTime, law_prefix, PMF.map_bind]
  congr 1
  funext r
  rw [lawA_relab Sum.inr _ A.machine (subPTM A.machine) (fun q inp work ans bit => rfl) O,
    PMF.map_comp, Machine.runWith, MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map]
  rfl

/-! ### Cost -/

theorem size_add_three_le' (s : ℕ) : Nat.size (3 + s) ≤ Nat.size s + 2 := by
  rw [Nat.size_le]
  have := Nat.lt_size_self s
  have h1 : 1 ≤ 2 ^ Nat.size s := Nat.one_le_two_pow
  rw [pow_add]
  omega

theorem size_succ_le (n : ℕ) : Nat.size (n + 1) ≤ Nat.size n + 1 := by
  rw [Nat.size_le]
  have := Nat.lt_size_self n
  rw [pow_succ]
  omega

/-- The cost factor of the submitting machine. -/
def subFactor (N : ℕ) : ℕ := 2 * N + 39

/-- **The cost of the submitting machine**: at most `(2 N + 39) · cost A`. -/
theorem cost_submit_le (A : Machine ops) (N : ℕ) : (submit A N).cost ≤ subFactor N * A.cost := by
  have hs : 1 ≤ A.states := Fin.pos A.machine.initial
  have hd : (submit A N).descLen = 6 * (3 + A.states) * 3 ^ A.tapes * 3 ^ (ops + 1) *
      Machine.entryBits A.tapes (3 + A.states) (ops + 1) := by
    rw [submit, Machine.descLen_ofPTMOps]
    simp [Fintype.card_sum, Fintype.card_fin]
  have hA : A.descLen = 6 * A.states * 3 ^ A.tapes * 3 ^ ops *
      Machine.entryBits A.tapes A.states ops := rfl
  have he : Machine.entryBits A.tapes (3 + A.states) (ops + 1) ≤
      3 * Machine.entryBits A.tapes A.states ops := by
    have := size_add_three_le' A.states
    have := size_succ_le ops
    simp only [Machine.entryBits]
    omega
  have hdl : (submit A N).descLen ≤ 36 * A.descLen := by
    rw [hd, hA]
    calc 6 * (3 + A.states) * 3 ^ A.tapes * 3 ^ (ops + 1) *
          Machine.entryBits A.tapes (3 + A.states) (ops + 1)
        ≤ 6 * (4 * A.states) * 3 ^ A.tapes * 3 ^ (ops + 1) *
          (3 * Machine.entryBits A.tapes A.states ops) := by gcongr; omega
      _ = 36 * (6 * A.states * 3 ^ A.tapes * 3 ^ ops * Machine.entryBits A.tapes A.states ops) := by
          ring
  have ht : (submit A N).time = 2 * N + 3 + A.time := rfl
  have h1 := A.one_le_cost
  unfold Machine.cost at h1 ⊢
  rw [ht, subFactor]
  nlinarith

end Foundations.InSubmit
