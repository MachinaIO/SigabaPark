import Definitions.Def_Foundations_ElGamal_Reduction

/-!
# The fetch kit: run a one-channel adversary on an input fetched from a new channel

Boneh–Shoup (v0.6), Section 11.5.2 (p. 448–451), proof of Theorem 11.5: the wrappers of an
ElGamal adversary `A` give `A` a public key computed at run time. The core's inlining kits run the
inlined machine on a fixed word or on the reduction's own input; `ElGamalR.FetchKit`
(`Def_Foundations_ElGamal_Reduction`) asks for a transformer `F N A : Machine 2` that first queries
its new channel `1` with the empty word and then runs `A` **on the answer**, `A`'s channel being
channel `0`. This file builds it and proves its law and cost, closing
`Foundations.ElGamalR.fetchKit_exists`.

## The machine (`fetchPTM M`, `fetch A`)

`A.tapes + 1` work tapes (`A`'s and a **flag** tape), states `Fin 3 ⊕ Fin A.states`, channels
`Fin 2`. No copy of the answer is made: `A`'s input head is **simulated by the answer head of
channel `1`**, as in cslib's `inputFromTape` (whose virtual input tape is here the answer):

1. state `inl 0`: query channel `1` with the (empty) buffer; the answer `r` is installed with the
   answer head at `0`;
2. state `inl 1`: move the flag head left; state `inl 2`: write the mark at cell `-1`, move back,
   and enter `A`'s initial state;
3. state `inr q`: `A`'s instruction for `q`, reading its input symbol under the answer head of
   channel `1` and its channel `0` as channel `0`; the input move `m` becomes the move
   `clampMove (answer symbol) (flag symbol) m` of the answer head of channel `1` and of the flag
   head (the clamping of the input head at the two ends of the input, cslib's `clampMove`); `A`'s
   queries go to channel `0`.

The configuration of `A` on input `r` is embedded (`emb`) with its input head at `p` as the answer
head of channel `1` at `p − 1` (the flag head too), so one step of the machine is one step of `A`
(`step_emb`, `receive_emb`), whatever the stateful oracle (`law_emb`, by induction on the clock with
the core's `law_succ_live`).

## Main results

* `runWith_fetch`: `(fetch A).runWith O x s = (O (1, []) s).bind fun r =>
  A.runWith (fun q => O (q.1.castSucc, q.2)) r.1 r.2`;
* `cost_fetch_le`: `cost (fetch A) ≤ 111 · cost A` (three extra states, one extra tape, one extra
  channel);
* `fetchKit : ElGamalR.FetchKit 111` and `fetchKit_exists'`.
-/

set_option linter.unusedSectionVars false

namespace Foundations.Fetch

open SigabaNeo Cslib Turing MultiTapeMachine

variable {k s : ℕ}

/-- The flag tape: the mark at cell `-1`. -/
def flagTape : ℤ → Option Bool := Function.update (fun _ => none) (-1) (some true)

/-- The states of the fetching machine. -/
abbrev FS (s : ℕ) : Type := Fin 3 ⊕ Fin s

/-- **An instruction of `A`, lifted**: the input move becomes the clamped move of the answer head
of channel `1` and of the flag head; channel `0` is `A`'s channel. -/
def liftAct (ans1 flag : Option Bool) :
    MultiTapeMachine.Action k Bool (Fin s) (Fin 1) → MultiTapeMachine.Action (k + 1) Bool (FS s) (Fin 2)
  | .step a qs am =>
    .step ⟨0, Fin.snoc (α := fun _ => Option (Option Bool) × SignType) a.workTapes
        (none, MultiTapeTM.clampMove ans1 flag a.inputTape), a.output, a.state.map Sum.inr⟩
      (fun o => if o = 0 then qs 0 else none)
      (fun o => if o = 0 then am 0 else MultiTapeTM.clampMove ans1 flag a.inputTape)
  | .query o next => .query o.castSucc (Sum.inr next)

/-- The instruction moving the flag head left. -/
def act1 : Turing.Action (k + 1) Bool (FS s) :=
  ⟨0, fun j => if j = Fin.last k then (none, -1) else (none, 0), none, some (.inl 2)⟩

/-- The instruction writing the mark and entering the state `q₀`. -/
def act2 (q₀ : Fin s) : Turing.Action (k + 1) Bool (FS s) :=
  ⟨0, fun j => if j = Fin.last k then (some (some true), 1) else (none, 0), none, some (.inr q₀)⟩

/-- **The fetching machine.** -/
def fetchPTM (M : MultiTapePTM k Bool (Fin s) (Fin 1)) : MultiTapePTM (k + 1) Bool (FS s) (Fin 2) where
  initial := .inl 0
  tr q _ work ans := fun bit => match q with
    | .inl i => if i = 0 then .query 1 (.inl 1)
        else if i = 1 then .step act1 (fun _ => none) (fun _ => 0)
        else .step (act2 M.initial) (fun _ => none) (fun _ => 0)
    | .inr q => liftAct (ans 1) (work (Fin.last k))
        (M.tr q (ans 1) (fun j => work j.castSucc) (fun _ => ans 0) bit)

/-- **The embedding** of a configuration of `A` on input `r`: its input head is the answer head of
channel `1` (and the flag head), shifted by one. -/
def emb {x r : List Bool} (pos : Fin (x.length + 2)) (c : Config k Bool (Fin s) (Fin 1) r) :
    Config (k + 1) Bool (FS s) (Fin 2) x where
  tapes :=
    { state := c.tapes.state.map Sum.inr
      inputPos := pos
      workTapes := Fin.snoc (α := fun _ => ℤ → Option Bool) c.tapes.workTapes flagTape
      workTapePos := Fin.snoc (α := fun _ => ℤ) c.tapes.workTapePos ((c.tapes.inputPos : ℤ) - 1)
      output := c.tapes.output }
  channels := fun o => if o = 0 then c.channels 0 else ⟨[], r, (c.tapes.inputPos : ℤ) - 1⟩

section Emb

variable {x r : List Bool} (pos : Fin (x.length + 2)) (c : Config k Bool (Fin s) (Fin 1) r)

theorem answerSymbol_one :
    (emb pos c).answerSymbols 1 = c.tapes.inputSymbol := by
  have hl := c.tapes.inputPos.isLt
  simp only [Config.answerSymbols, emb, show (1 : Fin 2) ≠ 0 by decide, if_false,
    Channel.answerSymbol]
  unfold Cfg.inputSymbol
  by_cases h0 : c.tapes.inputPos = 0
  · have : (c.tapes.inputPos.val : ℤ) = 0 := by rw [h0]; rfl
    rw [dif_pos h0]
    simp [this]
  · rw [dif_neg h0]
    have h0' : c.tapes.inputPos.val ≠ 0 := fun h => h0 (Fin.ext h)
    rw [if_pos (by omega)]
    by_cases h1 : c.tapes.inputPos = r.length + 1
    · rw [dif_pos h1]
      have : c.tapes.inputPos.val = r.length + 1 := h1
      rw [List.getElem?_eq_none (by omega)]
    · rw [dif_neg h1]
      have h1' : c.tapes.inputPos.val ≠ r.length + 1 := h1
      have e : ((c.tapes.inputPos.val : ℤ) - 1).toNat = c.tapes.inputPos.val - 1 := by omega
      rw [e, List.getElem?_eq_getElem (by omega)]

theorem answerSymbol_zero : (emb pos c).answerSymbols 0 = c.answerSymbols 0 := by
  simp [Config.answerSymbols, emb]

theorem flagSymbol :
    (emb pos c).tapes.workTapeSymbols (Fin.last k) =
      if c.tapes.inputPos.val = 0 then some true else none := by
  simp only [Cfg.workTapeSymbols, emb, Fin.snoc_last, flagTape]
  by_cases h : c.tapes.inputPos.val = 0
  · rw [if_pos h, h]; simp
  · rw [if_neg h, Function.update_of_ne (by omega)]

theorem workSymbol (j : Fin k) :
    (emb pos c).tapes.workTapeSymbols j.castSucc = c.tapes.workTapeSymbols j := by
  simp [Cfg.workTapeSymbols, emb]

/-- **One step of `A` is one step of the embedding.** -/
theorem step_emb (a : Turing.Action k Bool (Fin s)) (qs : Fin 1 → Option Bool)
    (am : Fin 1 → SignType) :
    (emb pos c).step ⟨0, Fin.snoc (α := fun _ => Option (Option Bool) × SignType) a.workTapes
        (none, MultiTapeTM.clampMove c.tapes.inputSymbol
          (if c.tapes.inputPos.val = 0 then some true else none) a.inputTape),
        a.output, a.state.map Sum.inr⟩
      (fun o => if o = 0 then qs 0 else none)
      (fun o => if o = 0 then am 0 else MultiTapeTM.clampMove c.tapes.inputSymbol
        (if c.tapes.inputPos.val = 0 then some true else none) a.inputTape) =
      emb pos (c.step a qs am) := by
  have hc := MultiTapeTM.val_moveInputPos_sub_one_eq_clampMove true c.tapes a.inputTape
  refine Config.ext ?_ ?_
  · refine Cfg.ext rfl (by simp [emb, Config.step, Turing.Action.apply]) ?_ ?_ rfl
    · funext j
      induction j using Fin.lastCases with
      | last => simp [emb, Config.step, Turing.Action.apply]
      | cast j => simp [emb, Config.step, Turing.Action.apply]
    · funext j
      induction j using Fin.lastCases with
      | last =>
        simp only [emb, Config.step, Turing.Action.apply_workTapePos, Fin.snoc_last,
          Turing.Action.apply_inputPos]
        rw [hc]
      | cast j => simp [emb, Config.step, Turing.Action.apply]
  · funext o
    by_cases ho : o = 0
    · subst ho
      simp [emb, Config.step]
    · have : o = 1 := by omega
      subst this
      simp only [emb, Config.step, show (1 : Fin 2) ≠ 0 by decide, if_false,
        Turing.Action.apply_inputPos, Option.toList_none, List.append_nil]
      rw [hc]

/-- **A query of `A` is a query of the embedding** on channel `0`. -/
theorem receive_emb (o : Fin 1) (next : Fin s) (w : List Bool) :
    (emb pos c).receive o.castSucc (Sum.inr next) w = emb pos (c.receive o next w) := by
  have ho : o = 0 := Subsingleton.elim _ _
  subst ho
  refine Config.ext rfl ?_
  funext o'
  by_cases h : o' = 0
  · subst h; simp [emb, Config.receive]
  · simp [emb, Config.receive, h, Function.update_of_ne h]

theorem queryBuffer_emb (o : Fin 1) :
    ((emb pos c).channels o.castSucc).queryBuffer = (c.channels o).queryBuffer := by
  have ho : o = 0 := Subsingleton.elim _ _
  subst ho
  simp [emb]

end Emb

/-! ### The law -/

section Law

variable {σ : Type} (M : MultiTapePTM k Bool (Fin s) (Fin 1))
  (O : Fin 2 × List Bool → StateT σ PMF (List Bool))

/-- **The simulation**: from an embedded configuration, `n` steps of the fetching machine are `n`
steps of `A` against the oracle on channel `0`. -/
theorem law_emb {x r : List Bool} (pos : Fin (x.length + 2)) (n : ℕ) :
    ∀ (c : Config k Bool (Fin s) (Fin 1) r) (t : σ),
      ProbOracleComp.runWith O ((fetchPTM M).runOracleConfigFrom n (emb pos c)) t =
        (ProbOracleComp.runWith (fun q => O (q.1.castSucc, q.2)) (M.runOracleConfigFrom n c)
          t).map (fun p => (emb pos p.1, p.2)) := by
  induction n with
  | zero =>
    intro c t
    rw [law_zero, law_zero, PMF.pure_map]
  | succ n ih =>
    intro c t
    cases hq : c.tapes.state with
    | none =>
      have he : (emb pos c).tapes.state = none := by simp [emb, hq]
      rw [law_halted _ _ _ _ _ he, law_halted _ _ _ _ _ hq, PMF.pure_map]
    | some q =>
      have he : (emb pos c).tapes.state = some (Sum.inr q) := by simp [emb, hq]
      rw [law_succ_live _ _ _ _ _ he, law_succ_live _ _ _ _ _ hq, PMF.map_bind]
      refine congrArg _ (funext fun bit => ?_)
      have htr : (fetchPTM M).tr (Sum.inr q) (emb pos c).tapes.inputSymbol
          (emb pos c).tapes.workTapeSymbols (emb pos c).answerSymbols bit =
          liftAct c.tapes.inputSymbol (if c.tapes.inputPos.val = 0 then some true else none)
            (M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit) := by
        show liftAct _ _ (M.tr q _ _ _ bit) = _
        have e1 : (fun j : Fin k => (emb pos c).tapes.workTapeSymbols j.castSucc) =
            c.tapes.workTapeSymbols := funext (workSymbol pos c)
        have e2 : (fun _ : Fin 1 => (emb pos c).answerSymbols 0) = c.answerSymbols := by
          funext o
          have ho : o = 0 := Subsingleton.elim _ _
          subst ho
          exact answerSymbol_zero pos c
        rw [answerSymbol_one, flagSymbol, e1, e2]
      rw [htr]
      cases M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
      | step a qs am =>
        simp only [liftAct, stepLaw]
        rw [step_emb, ih]
      | query o next =>
        simp only [liftAct, stepLaw]
        rw [queryBuffer_emb, PMF.map_bind]
        refine congrArg _ (funext fun w => ?_)
        rw [receive_emb, ih]

/-- **The first three steps**: the query of channel `1`, then the flag. -/
theorem law_prep (x : List Bool) (n : ℕ) (t : σ) :
    ProbOracleComp.runWith O ((fetchPTM M).runOracleConfigFrom (n + 3)
        ((fetchPTM M).initialConfig x)) t =
      (O (1, []) t).bind fun w =>
        ProbOracleComp.runWith O ((fetchPTM M).runOracleConfigFrom n
          (emb (1 : Fin (x.length + 2)) (M.initialConfig w.1))) w.2 := by
  have h0 : ((fetchPTM M).initialConfig x).tapes.state = some (Sum.inl 0) := rfl
  rw [show n + 3 = (n + 2) + 1 by ring, law_succ_live _ _ _ _ _ h0]
  have t0 : ∀ bit, (fetchPTM M).tr (Sum.inl 0) ((fetchPTM M).initialConfig x).tapes.inputSymbol
      ((fetchPTM M).initialConfig x).tapes.workTapeSymbols
      ((fetchPTM M).initialConfig x).answerSymbols bit = .query 1 (Sum.inl 1) := fun _ => rfl
  simp only [t0, stepLaw]
  rw [PMF.bind_const]
  refine congrArg _ (funext fun w => ?_)
  set c1 := ((fetchPTM M).initialConfig x).receive 1 (Sum.inl 1) w.1 with hc1
  have h1 : c1.tapes.state = some (Sum.inl 1) := rfl
  rw [law_succ_det _ _ _ _ _ h1 (action := act1) (symbol := fun _ => none) (move := fun _ => 0)
    (fun bit => rfl)]
  set c2 := c1.step act1 (fun _ => none) (fun _ => 0) with hc2
  have h2 : c2.tapes.state = some (Sum.inl 2) := rfl
  rw [law_succ_det _ _ _ _ _ h2 (action := act2 M.initial) (symbol := fun _ => none)
    (move := fun _ => 0) (fun bit => rfl)]
  congr 2
  refine Config.ext ?_ ?_
  · refine Cfg.ext rfl ?_ ?_ ?_ rfl
    · simp [hc2, hc1, act2, act1, Config.step, Config.receive, Turing.Action.apply, emb,
        MultiTapeMachine.initialConfig, Cfg.init]
    · funext j
      induction j using Fin.lastCases with
      | last =>
        simp [hc2, hc1, act2, act1, Config.step, Config.receive, Turing.Action.apply, emb,
          MultiTapeMachine.initialConfig, Cfg.init, flagTape]
      | cast j =>
        simp [hc2, hc1, act2, act1, Config.step, Config.receive, Turing.Action.apply, emb,
          MultiTapeMachine.initialConfig, Cfg.init, Fin.castSucc_ne_last]
    · funext j
      induction j using Fin.lastCases with
      | last =>
        simp [hc2, hc1, act2, act1, Config.step, Config.receive, Turing.Action.apply, emb,
          MultiTapeMachine.initialConfig, Cfg.init]
      | cast j =>
        simp [hc2, hc1, act2, act1, Config.step, Config.receive, Turing.Action.apply, emb,
          MultiTapeMachine.initialConfig, Cfg.init, Fin.castSucc_ne_last]
  · funext o
    by_cases ho : o = 0
    · subst ho
      simp [hc2, hc1, Config.step, Config.receive, emb, MultiTapeMachine.initialConfig]
    · have : o = 1 := by omega
      subst this
      simp [hc2, hc1, Config.step, Config.receive, emb, MultiTapeMachine.initialConfig, Cfg.init]

end Law

/-! ### The machine and its law -/

/-- **The fetching machine** of `A`. -/
noncomputable def fetch (A : Machine 1) : Machine 2 :=
  Machine.ofPTMOps (fetchPTM A.machine) (A.time + 3)

/-- **The law of the fetching machine.** -/
theorem runWith_fetch {σ : Type} (A : Machine 1) (O : Fin 2 × List Bool → StateT σ PMF (List Bool))
    (x : List Bool) (t : σ) :
    (fetch A).runWith O x t =
      (O (1, []) t).bind fun w => A.runWith (fun q => O (q.1.castSucc, q.2)) w.1 w.2 := by
  rw [fetch, Machine.runWith_ofPTMOps, MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map,
    law_prep, PMF.map_bind]
  refine congrArg _ (funext fun w => ?_)
  rw [law_emb, PMF.map_comp, Machine.runWith, MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map]
  rfl

/-! ### Cost -/

theorem size_add_three_le (s : ℕ) : Nat.size (3 + s) ≤ Nat.size s + 2 := by
  rw [Nat.size_le]
  have := Nat.lt_size_self s
  have h1 : 1 ≤ 2 ^ Nat.size s := Nat.one_le_two_pow
  rw [pow_add]
  omega

/-- **The cost of the fetching machine**: at most `111` times that of `A`. -/
theorem cost_fetch_le (A : Machine 1) : (fetch A).cost ≤ 111 * A.cost := by
  have hs : 1 ≤ A.states := Fin.pos A.machine.initial
  have hd : (fetch A).descLen = 6 * (3 + A.states) * 3 ^ (A.tapes + 1) * 3 ^ 2 *
      Machine.entryBits (A.tapes + 1) (3 + A.states) 2 := by
    rw [fetch, Machine.descLen_ofPTMOps]
    simp [Fintype.card_sum, Fintype.card_fin]
  have hA : A.descLen = 6 * A.states * 3 ^ A.tapes * 3 ^ 1 *
      Machine.entryBits A.tapes A.states 1 := rfl
  have he : Machine.entryBits (A.tapes + 1) (3 + A.states) 2 ≤
      3 * Machine.entryBits A.tapes A.states 1 := by
    have := size_add_three_le A.states
    have h2 : Nat.size 2 = 2 := by decide
    have h1 : Nat.size 1 = 1 := by decide
    simp only [Machine.entryBits, h1, h2]
    omega
  have hdl : (fetch A).descLen ≤ 108 * A.descLen := by
    rw [hd, hA]
    calc 6 * (3 + A.states) * 3 ^ (A.tapes + 1) * 3 ^ 2 *
          Machine.entryBits (A.tapes + 1) (3 + A.states) 2
        ≤ 6 * (4 * A.states) * 3 ^ (A.tapes + 1) * 3 ^ 2 *
          (3 * Machine.entryBits A.tapes A.states 1) := by gcongr; omega
      _ = 108 * (6 * A.states * 3 ^ A.tapes * 3 ^ 1 * Machine.entryBits A.tapes A.states 1) := by
          ring
  have ht : (fetch A).time = A.time + 3 := rfl
  have h1 := A.one_le_cost
  unfold Machine.cost at h1 ⊢
  rw [ht]
  omega

/-- **The fetch kit.** -/
noncomputable def fetchKit : ElGamalR.FetchKit 111 where
  F _ A := fetch A
  law _ A _ O x s _ := runWith_fetch A O x s
  cost_le N A := (cost_fetch_le A).trans (by
    have := A.one_le_cost
    calc 111 * A.cost ≤ 111 * (N + 1) * A.cost := by
          apply Nat.mul_le_mul_right; nlinarith
      _ = _ := rfl)

theorem fetchKit_exists' : ∃ c : ℕ, Nonempty (ElGamalR.FetchKit c) := ⟨111, ⟨fetchKit⟩⟩

end Foundations.Fetch
