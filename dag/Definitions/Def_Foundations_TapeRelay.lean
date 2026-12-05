import Definitions.Def_Foundations_InlineRelay

/-!
# Relaying reductions with the query history on work tapes

The relay kit of `Def_Foundations_InlineRelay` keeps everything it monitors (the adversary's
output and the set of its queries) in the **finite control**: for reductions such as Theorem 6.2's
PRF adversary (Boneh–Shoup, Section 6.3) the monitor holds a `Finset` of words of `n` bits, so
the description of the reduction has `2^(2^n)`-ish states and its cost factor is doubly
exponential in the message length. This file builds the same kind of reduction with the data on
**work tapes**: the control only holds a small *router* (a finite automaton whose number of states
is polynomial in the lengths it counts), the history of queries is written on two tapes as the
adversary writes it, and the final check is a **linear scan** of the history.

## The router (`Router`)

A finite automaton `Ou` reading the adversary's output bits; in state `u`, the bit `b` is
**routed** to tape `dest u b` (`0`: dropped, `1`: the first part `Xp` of the finisher's query,
`2`: its second part `Xm`, `3`: the expected answer `Vt`). `acc` says whether the output is a
candidate (its final state). The words routed to the tapes are `route o i`; the finisher's query
is `xw o = route o 1 ++ route o 2` and the expected answer `vw o = route o 3`. `xB`, `vB` bound
them for accepted outputs (`Bounded`); they only enter the clock.

## The machine (`relayPTM R M T w₀`, `trelay R A w₀`)

`A.tapes + 8` work tapes: `A`'s work tapes, `Xp`, `Xm`, `Vt` (the routed output), `Hd`, `Hm` (the
history: data and marks), a blank track, a unary clock and a flag (the last three as in
`Def_Foundations_InlineRelay`; the clock preparation uses the first `A.tapes + 6` tapes as counter
tracks). Phases:

1. the core's digit-counter preparation writes a clock of `T = A.time` cells;
2. **simulation**: each step of `A` (on the fixed virtual input `w₀`) is performed with the
   machine's own channel; a bit written on the query buffer is also written on `Hd` (with a
   mark `1` on `Hm`), a query is followed by a tick step that writes the separator `0` on `Hd` and
   `Hm`, and an output bit of `A` is routed by the router to `Xp`, `Xm` or `Vt`. So after the
   queries `q₁, …, q_k` and a leftover buffer `b`, `Hd = q₁ 0 q₂ 0 ⋯ q_k 0 b` and
   `Hm = 1^|q₁| 0 ⋯ 1^|q_k| 0 1^|b|` (`hdW`, `hmW`);
3. **finisher** (`finTr`): if the router rejects, output `0`. Otherwise append `Xm` to `Xp`
   (the query `x`), rewind, **scan the history** comparing each complete entry with `x` (on a
   mismatch skip to the separator and rewind `Xp`): if `x` was queried output `0`; otherwise flush
   the leftover buffer (one query whose answer is ignored), query `x`, and compare the answer
   with `Vt`: output `1` iff they are equal.

All finisher phases move their heads linearly: the finisher takes at most
`(T + 1) (xB + 3) + 2 T + 4 xB + 3 vB + 20` steps (`finTime`), linear in the clock `T` for fixed
`xB`, `vB`, and its control has 20 states.

This file defines the machine and proves the laws of the finisher's phases (rewinding, copying,
writing, comparing, emitting). The scan, the simulation, the law of the whole machine and its cost
are in `Def_Foundations_TapeRelay_Scan` and `Def_Foundations_TapeRelay_Law`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.TRelay

open SigabaNeo Cslib Turing MultiTapeMachine

/-! ### Routers -/

/-- **A router**: a finite automaton reading the adversary's output, routing each bit to one of
the finisher's tapes (`dest`: `0` drop, `1` `Xp`, `2` `Xm`, `3` `Vt`), and accepting or rejecting
the output by its final state. `xB`, `vB` bound the routed query and expected answer of accepted
outputs (`Bounded`). -/
structure Router where
  /-- The states. -/
  Ou : Type
  [ouFin : Fintype Ou]
  [ouDec : DecidableEq Ou]
  /-- The start. -/
  ou0 : Ou
  /-- A step. -/
  ouStep : Ou → Bool → Ou
  /-- The destination of the bit `b` read in state `u`. -/
  dest : Ou → Bool → Fin 4
  /-- Acceptance of the final state. -/
  acc : Ou → Bool
  /-- A bound on the routed query of accepted outputs. -/
  xB : ℕ
  /-- A bound on the routed expected answer of accepted outputs. -/
  vB : ℕ

attribute [instance] Router.ouFin Router.ouDec

namespace Router

variable (R : Router)

/-- The router after a word. -/
def ouRun (o : List Bool) : R.Ou := o.foldl R.ouStep R.ou0

/-- The router after an optional bit. -/
def ouNext (u : R.Ou) (ob : Option Bool) : R.Ou :=
  match ob with
  | some b => R.ouStep u b
  | none => u

/-- The bits of `o` routed to `i`, from the state `u`. -/
def routeFrom : R.Ou → List Bool → Fin 4 → List Bool
  | _, [], _ => []
  | u, b :: o, i => (if R.dest u b = i then [b] else []) ++ routeFrom (R.ouStep u b) o i

/-- The bits of the output `o` routed to `i`. -/
def route (o : List Bool) (i : Fin 4) : List Bool := R.routeFrom R.ou0 o i

/-- The finisher's query: the bits routed to `Xp`, then those routed to `Xm`. -/
def xw (o : List Bool) : List Bool := R.route o 1 ++ R.route o 2

/-- The expected answer: the bits routed to `Vt`. -/
def vw (o : List Bool) : List Bool := R.route o 3

/-- The routed copy of an optional output bit. -/
def routeOut (u : R.Ou) (ob : Option Bool) (i : Fin 4) : Option Bool :=
  match ob with
  | some b => if R.dest u b = i then some b else none
  | none => none

/-- The bounds `xB`, `vB` hold for accepted outputs. -/
def Bounded : Prop :=
  ∀ o, R.acc (R.ouRun o) = true → (R.xw o).length ≤ R.xB ∧ (R.vw o).length ≤ R.vB

theorem routeFrom_snoc (i : Fin 4) : ∀ (o : List Bool) (u : R.Ou) (b : Bool),
    R.routeFrom u (o ++ [b]) i =
      R.routeFrom u o i ++ (if R.dest (o.foldl R.ouStep u) b = i then [b] else []) := by
  intro o
  induction o with
  | nil => intro u b; simp [routeFrom]; rfl
  | cons c o ih =>
    intro u b
    simp only [List.cons_append, routeFrom, ih, List.foldl_cons, List.append_assoc]
    rfl

theorem route_snoc (o : List Bool) (ob : Option Bool) (i : Fin 4) :
    R.route (o ++ ob.toList) i = R.route o i ++ (R.routeOut (R.ouRun o) ob i).toList := by
  rcases ob with _ | b
  · simp [routeOut]
  · simp only [Option.toList_some, route, routeFrom_snoc, routeOut, ouRun]
    by_cases h : R.dest (List.foldl R.ouStep R.ou0 o) b = i <;> simp [h]

theorem ouRun_snoc (o : List Bool) (ob : Option Bool) :
    R.ouRun (o ++ ob.toList) = R.ouNext (R.ouRun o) ob := by
  rcases ob with _ | b <;> simp [ouRun, ouNext]

end Router

/-! ### The history words -/

/-- The data tape of the history `h` with the leftover buffer `b`. -/
def hdW (h : List (List Bool)) (b : List Bool) : List Bool :=
  (h.map fun q => q ++ [false]).flatten ++ b

/-- The mark tape of the history `h` with the leftover buffer `b`. -/
def hmW (h : List (List Bool)) (b : List Bool) : List Bool :=
  (h.map fun q => List.replicate q.length true ++ [false]).flatten ++ List.replicate b.length true

theorem length_hmW (h : List (List Bool)) (b : List Bool) :
    (hmW h b).length = (hdW h b).length := by
  unfold hmW hdW
  simp [List.length_flatten, Function.comp_def]

theorem hdW_snoc (h : List (List Bool)) (b : List Bool) (c : Bool) :
    hdW h (b ++ [c]) = hdW h b ++ [c] := by
  simp [hdW]

theorem hmW_snoc (h : List (List Bool)) (b : List Bool) :
    hmW h (b ++ [true]) = hmW h b ++ [true] := by
  simp [hmW, List.replicate_succ']

theorem hdW_sep (h : List (List Bool)) (b : List Bool) :
    hdW (h ++ [b]) [] = hdW h b ++ [false] := by
  simp [hdW]

theorem hmW_sep (h : List (List Bool)) (b : List Bool) :
    hmW (h ++ [b]) [] = hmW h b ++ [false] := by
  simp [hmW]

/-! ### Tapes, states, actions -/

section Defs

variable (kA : ℕ)

/-- The work tape `i` of the adversary. -/
def wt {kA : ℕ} (i : Fin kA) : Fin (kA + 5 + 3) := ⟨i.val, by omega⟩

/-- The first part of the finisher's query. -/
def tXp : Fin (kA + 5 + 3) := ⟨kA, by omega⟩

/-- The second part of the finisher's query. -/
def tXm : Fin (kA + 5 + 3) := ⟨kA + 1, by omega⟩

/-- The expected answer. -/
def tVt : Fin (kA + 5 + 3) := ⟨kA + 2, by omega⟩

/-- The history data. -/
def tHd : Fin (kA + 5 + 3) := ⟨kA + 3, by omega⟩

/-- The history marks. -/
def tHm : Fin (kA + 5 + 3) := ⟨kA + 4, by omega⟩

/-- The clock. -/
def tCk : Fin (kA + 5 + 3) := ⟨kA + 6, by omega⟩

/-- Tape actions. -/
abbrev TW : Type := Fin (kA + 5 + 3) → Option (Option Bool) × SignType

/-- No tape action. -/
def noW : TW kA := fun _ => (none, 0)

/-- Move the heads of the tapes `l` by `d`. -/
def mvs (l : List (Fin (kA + 5 + 3))) (d : SignType) : TW kA :=
  fun j => if j ∈ l then (none, d) else (none, 0)

/-- Write an optional bit and move right (nothing for `none`). -/
def wr (o : Option Bool) : Option (Option Bool) × SignType :=
  match o with
  | some b => (some (some b), 1)
  | none => (none, 0)

/-- Copy a bit of `Xm` to `Xp`. -/
def cpW (b : Bool) : TW kA :=
  fun j => if j = tXp kA then (some (some b), 1) else if j = tXm kA then (none, 1) else (none, 0)

/-- The separator after a query, and the clock tick. -/
def tickW : TW kA :=
  fun j => if j.val = kA + 3 ∨ j.val = kA + 4 then (some (some false), 1)
    else if j.val = kA + 6 then (none, 1) else (none, 0)

end Defs

/-- An action that keeps the input head. -/
def mkA {kA : ℕ} {S : Type} (W : TW kA) (out : Option Bool) (q : Option S) :
    Turing.Action (kA + 5 + 3) Bool S := ⟨0, W, out, q⟩

/-- No channel writes. -/
def noSy : Fin 1 → Option Bool := fun _ => none

/-- No answer-head moves. -/
def noMv : Fin 1 → SignType := fun _ => 0

/-- The finisher's states: rewinding (`r`, stage) and the other phases. Rewinds: `0` `Xm`,
`1` `Xp`, `2` `Hd`/`Hm`, `3` `Xp` back to the scan, `4` `Xp` to the flush, `5` `Vt`. Phases:
`0` copy, `1` match, `2` skip, `3` flush, `4` write, `5` compare, `6` output `0`, `7` output `1`. -/
abbrev FinS : Type := (Fin 6 × Bool) ⊕ Fin 8

/-- The tapes moved by rewind `r`. -/
def rwTapes (kA : ℕ) (r : Fin 6) : List (Fin (kA + 5 + 3)) :=
  if r.val = 0 then [tXm kA] else if r.val = 2 then [tHd kA, tHm kA]
  else if r.val = 5 then [tVt kA] else [tXp kA]

/-- The tape read by rewind `r`. -/
def rwCond (kA : ℕ) (r : Fin 6) : Fin (kA + 5 + 3) :=
  if r.val = 0 then tXm kA else if r.val = 2 then tHm kA else if r.val = 5 then tVt kA else tXp kA

/-- The phase after rewind `r`. -/
def rwNext (r : Fin 6) : FinS :=
  if r.val = 0 then .inr 0 else if r.val = 1 then .inl (2, false)
  else if r.val = 4 then .inr 3 else if r.val = 5 then .inr 5 else .inr 1

theorem rwCond_mem (kA : ℕ) (r : Fin 6) : rwCond kA r ∈ rwTapes kA r := by
  unfold rwCond rwTapes; split_ifs <;> simp

section Machine

variable (R : Router) {kA : ℕ} {SA : Type} [Fintype SA] [DecidableEq SA]
  (M : MultiTapePTM kA Bool SA (Fin 1)) (T : ℕ) (w₀ : List Bool)

/-- The simulation states: the adversary's state and virtual input head, the router, and the
flag of the tick owed by a query. -/
abbrev SimS (SA : Type) (w₀ : List Bool) : Type := (SA × Fin (w₀.length + 2)) × (R.Ou × Bool)

/-- The states: the clock preparation, the simulation, the finisher. -/
abbrev BS (kA : ℕ) (SA : Type) (T : ℕ) (w₀ : List Bool) : Type :=
  Compose.DigitPrep.DState (kA + 5) T ⊕ (SimS R SA w₀ ⊕ FinS)

variable {R} {T}

/-- A simulation state. -/
def sSim (q : SA) (ip : Fin (w₀.length + 2)) (u : R.Ou) : BS R kA SA T w₀ :=
  .inr (.inl ((q, ip), (u, false)))

/-- The tick owed by a query. -/
def sTick (q : SA) (ip : Fin (w₀.length + 2)) (u : R.Ou) : BS R kA SA T w₀ :=
  .inr (.inl ((q, ip), (u, true)))

/-- A finisher state. -/
def fS (f : FinS) : BS R kA SA T w₀ := .inr (.inr f)

/-- The finisher's start from the router's state. -/
def finOf (u : R.Ou) : BS R kA SA T w₀ := fS w₀ (if R.acc u then .inl (0, false) else .inr 6)

variable (R) (T)

/-- The tape actions of a simulated step in router state `u`: the adversary's work tapes, the
routed output bit, the history (the channel symbol `sy`), the clock tick. -/
def simW {S : Type} (a : Turing.Action kA Bool S) (u : R.Ou) (sy : Option Bool) : TW kA :=
  fun j => if h : j.val < kA then a.workTapes ⟨j.val, h⟩
    else if j.val = kA then wr (R.routeOut u a.output 1)
    else if j.val = kA + 1 then wr (R.routeOut u a.output 2)
    else if j.val = kA + 2 then wr (R.routeOut u a.output 3)
    else if j.val = kA + 3 then wr sy
    else if j.val = kA + 4 then wr (sy.map fun _ => true)
    else if j.val = kA + 6 then (none, 1) else (none, 0)

/-- The symbol under the virtual input head on the word `w₀`. -/
def vsym (ip : Fin (w₀.length + 2)) : Option Bool :=
  (⟨none, ip, fun _ _ => none, fun _ => 0, []⟩ : Cfg 0 Bool Unit w₀).inputSymbol

/-- The start of the simulation. -/
def ip1 : Fin (w₀.length + 2) := ⟨1, by omega⟩

/-- An instruction of the clock preparation, the halt replaced by the start of the simulation. -/
def liftAct (a : Turing.Action (kA + 5 + 3) Bool (Compose.DigitPrep.DState (kA + 5) T)) :
    Turing.Action (kA + 5 + 3) Bool (BS R kA SA T w₀) :=
  ⟨a.inputTape, a.workTapes, a.output,
    some (match a.state with
      | some d => .inl d
      | none => sSim w₀ M.initial (ip1 w₀) R.ou0)⟩

/-- A step of the simulation in state `(q, ip, u)`, the coin `bit`. -/
def simTr (q : SA) (ip : Fin (w₀.length + 2)) (u : R.Ou) (w : Fin (kA + 5 + 3) → Option Bool)
    (ans : Fin 1 → Option Bool) (bit : Bool) :
    MultiTapeMachine.Action (kA + 5 + 3) Bool (BS R kA SA T w₀) (Fin 1) :=
  if w (tCk kA) ≠ some true then .step (mkA (noW kA) none (some (finOf w₀ u))) noSy noMv
  else match M.tr q (vsym w₀ ip) (fun i => w (wt i)) ans bit with
    | .step a sy mv => .step (mkA (simW R a u (sy 0)) none (some (match a.state with
        | some q' => sSim w₀ q' (moveInputPos ip a.inputTape) (R.ouNext u a.output)
        | none => finOf w₀ (R.ouNext u a.output)))) sy mv
    | .query o nx => .query o (sTick w₀ nx ip u)

/-- A step of the finisher's phases other than the rewinds. -/
def opTr (i : Fin 8) (w : Fin (kA + 5 + 3) → Option Bool) (ans : Fin 1 → Option Bool) :
    MultiTapeMachine.Action (kA + 5 + 3) Bool (BS R kA SA T w₀) (Fin 1) :=
  if i.val = 0 then
    (match w (tXm kA) with
      | some b => .step (mkA (cpW kA b) none (some (fS w₀ (.inr 0)))) noSy noMv
      | none => .step (mkA (noW kA) none (some (fS w₀ (.inl (1, false))))) noSy noMv)
  else if i.val = 1 then
    (match w (tHm kA) with
      | none => .step (mkA (noW kA) none (some (fS w₀ (.inl (4, false))))) noSy noMv
      | some true =>
        if w (tXp kA) = w (tHd kA) then
          .step (mkA (mvs kA [tHd kA, tHm kA, tXp kA] 1) none (some (fS w₀ (.inr 1)))) noSy noMv
        else .step (mkA (mvs kA [tHd kA, tHm kA] 1) none (some (fS w₀ (.inr 2)))) noSy noMv
      | some false =>
        if w (tXp kA) = none then .step (mkA (noW kA) none (some (fS w₀ (.inr 6)))) noSy noMv
        else .step (mkA (mvs kA [tHd kA, tHm kA] 1) none (some (fS w₀ (.inl (3, false))))) noSy
          noMv)
  else if i.val = 2 then
    (match w (tHm kA) with
      | none => .step (mkA (noW kA) none (some (fS w₀ (.inl (4, false))))) noSy noMv
      | some true => .step (mkA (mvs kA [tHd kA, tHm kA] 1) none (some (fS w₀ (.inr 2)))) noSy noMv
      | some false =>
        .step (mkA (mvs kA [tHd kA, tHm kA] 1) none (some (fS w₀ (.inl (3, false))))) noSy noMv)
  else if i.val = 3 then .query 0 (fS w₀ (.inr 4))
  else if i.val = 4 then
    (match w (tXp kA) with
      | some b => .step (mkA (mvs kA [tXp kA] 1) none (some (fS w₀ (.inr 4)))) (fun _ => some b) noMv
      | none => .query 0 (fS w₀ (.inl (5, false))))
  else if i.val = 5 then
    (if ans 0 = w (tVt kA) then
      (if ans 0 = none then .step (mkA (noW kA) none (some (fS w₀ (.inr 7)))) noSy noMv
        else .step (mkA (mvs kA [tVt kA] 1) none (some (fS w₀ (.inr 5)))) noSy (fun _ => 1))
    else .step (mkA (noW kA) none (some (fS w₀ (.inr 6)))) noSy noMv)
  else if i.val = 6 then .step (mkA (noW kA) (some false) none) noSy noMv
  else .step (mkA (noW kA) (some true) none) noSy noMv

section OpEqs

variable {R T w₀} (w : Fin (kA + 5 + 3) → Option Bool) (ans : Fin 1 → Option Bool)

theorem opTr_0 : opTr R T (kA := kA) (SA := SA) w₀ 0 w ans =
    (match w (tXm kA) with
      | some b => .step (mkA (cpW kA b) none (some (fS w₀ (.inr 0)))) noSy noMv
      | none => .step (mkA (noW kA) none (some (fS w₀ (.inl (1, false))))) noSy noMv) := rfl

theorem opTr_1 : opTr R T (kA := kA) (SA := SA) w₀ 1 w ans =
    (match w (tHm kA) with
      | none => .step (mkA (noW kA) none (some (fS w₀ (.inl (4, false))))) noSy noMv
      | some true =>
        if w (tXp kA) = w (tHd kA) then
          .step (mkA (mvs kA [tHd kA, tHm kA, tXp kA] 1) none (some (fS w₀ (.inr 1)))) noSy noMv
        else .step (mkA (mvs kA [tHd kA, tHm kA] 1) none (some (fS w₀ (.inr 2)))) noSy noMv
      | some false =>
        if w (tXp kA) = none then .step (mkA (noW kA) none (some (fS w₀ (.inr 6)))) noSy noMv
        else .step (mkA (mvs kA [tHd kA, tHm kA] 1) none (some (fS w₀ (.inl (3, false))))) noSy
          noMv) := rfl

theorem opTr_2 : opTr R T (kA := kA) (SA := SA) w₀ 2 w ans =
    (match w (tHm kA) with
      | none => .step (mkA (noW kA) none (some (fS w₀ (.inl (4, false))))) noSy noMv
      | some true => .step (mkA (mvs kA [tHd kA, tHm kA] 1) none (some (fS w₀ (.inr 2)))) noSy noMv
      | some false =>
        .step (mkA (mvs kA [tHd kA, tHm kA] 1) none (some (fS w₀ (.inl (3, false))))) noSy noMv) :=
  rfl

theorem opTr_3 : opTr R T (kA := kA) (SA := SA) w₀ 3 w ans = .query 0 (fS w₀ (.inr 4)) := rfl

theorem opTr_4 : opTr R T (kA := kA) (SA := SA) w₀ 4 w ans =
    (match w (tXp kA) with
      | some b => .step (mkA (mvs kA [tXp kA] 1) none (some (fS w₀ (.inr 4)))) (fun _ => some b) noMv
      | none => .query 0 (fS w₀ (.inl (5, false)))) := rfl

theorem opTr_5 : opTr R T (kA := kA) (SA := SA) w₀ 5 w ans =
    (if ans 0 = w (tVt kA) then
      (if ans 0 = none then .step (mkA (noW kA) none (some (fS w₀ (.inr 7)))) noSy noMv
        else .step (mkA (mvs kA [tVt kA] 1) none (some (fS w₀ (.inr 5)))) noSy (fun _ => 1))
    else .step (mkA (noW kA) none (some (fS w₀ (.inr 6)))) noSy noMv) := rfl

theorem opTr_6 : opTr R T (kA := kA) (SA := SA) w₀ 6 w ans =
    .step (mkA (noW kA) (some false) none) noSy noMv := rfl

theorem opTr_7 : opTr R T (kA := kA) (SA := SA) w₀ 7 w ans =
    .step (mkA (noW kA) (some true) none) noSy noMv := rfl

end OpEqs

/-- A step of the finisher. -/
def finTr (f : FinS) (w : Fin (kA + 5 + 3) → Option Bool) (ans : Fin 1 → Option Bool) :
    MultiTapeMachine.Action (kA + 5 + 3) Bool (BS R kA SA T w₀) (Fin 1) :=
  match f with
  | .inl (r, false) =>
    .step (mkA (mvs kA (rwTapes kA r) (-1)) none (some (fS w₀ (.inl (r, true))))) noSy noMv
  | .inl (r, true) =>
    if w (rwCond kA r) = none then
      .step (mkA (mvs kA (rwTapes kA r) 1) none (some (fS w₀ (rwNext r)))) noSy noMv
    else .step (mkA (mvs kA (rwTapes kA r) (-1)) none (some (fS w₀ (.inl (r, true))))) noSy noMv
  | .inr i => opTr R T w₀ i w ans

/-- The transitions. -/
def trB (q : BS R kA SA T w₀) (w : Fin (kA + 5 + 3) → Option Bool) (ans : Fin 1 → Option Bool)
    (bit : Bool) : MultiTapeMachine.Action (kA + 5 + 3) Bool (BS R kA SA T w₀) (Fin 1) :=
  match q with
  | .inl d => .step (liftAct R M T w₀ (Compose.DigitPrep.dAct (kA + 5) T d w)) noSy noMv
  | .inr (.inl ((q, ip), (u, false))) => simTr R M T w₀ q ip u w ans bit
  | .inr (.inl ((q, ip), (u, true))) =>
    .step (mkA (tickW kA) none (some (sSim w₀ q ip u))) noSy noMv
  | .inr (.inr f) => finTr R T w₀ f w ans

/-- **The tape relay machine**: prepare a clock of `T` cells, run `M` on the virtual input `w₀`
with its channel relayed to the machine's own channel under the clock while recording the
history and routing the output on tapes, then run the finisher. -/
def relayPTM : MultiTapePTM (kA + 5 + 3) Bool (BS R kA SA T w₀) (Fin 1) where
  initial := .inl (Compose.DigitPrep.dprepTM (kA + 5) T).initial
  tr q _ w ans := fun bit => trB R M T w₀ q w ans bit

end Machine

/-! ### Configurations of the finisher and their steps -/

section FinSteps

variable {R : Router} {kA : ℕ} {SA : Type} [Fintype SA] [DecidableEq SA]
  {M : MultiTapePTM kA Bool SA (Fin 1)} {T : ℕ} {w₀ : List Bool}
  {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) {x : List Bool}

variable (R M T w₀) in
/-- The law of the relay machine after `N` steps from `c`, against the oracle `O`. -/
noncomputable def lawB (N : ℕ) (c : Config (kA + 5 + 3) Bool (BS R kA SA T w₀) (Fin 1) x)
    (s : σ) : PMF (Config (kA + 5 + 3) Bool (BS R kA SA T w₀) (Fin 1) x × σ) :=
  ProbOracleComp.runWith O ((relayPTM R M T w₀).runOracleConfigFrom N c) s

/-- A configuration of the relay machine: state `q`, input head `ip`, tapes `W` with heads `P`,
channel `ch`, output `out`. -/
def fc (q : BS R kA SA T w₀) (ip : Fin (x.length + 2)) (W : Fin (kA + 5 + 3) → ℤ → Option Bool)
    (P : Fin (kA + 5 + 3) → ℤ) (ch : Channel Bool) (out : List Bool) :
    Config (kA + 5 + 3) Bool (BS R kA SA T w₀) (Fin 1) x :=
  ⟨⟨some q, ip, W, P, out⟩, fun _ => ch⟩

/-- The heads `P` with those of `l` moved by `d`. -/
def movP (l : List (Fin (kA + 5 + 3))) (d : ℤ) (P : Fin (kA + 5 + 3) → ℤ) :
    Fin (kA + 5 + 3) → ℤ := fun j => if j ∈ l then P j + d else P j

theorem fc_step_mvs (q q' : BS R kA SA T w₀) (ip : Fin (x.length + 2))
    (W : Fin (kA + 5 + 3) → ℤ → Option Bool) (P : Fin (kA + 5 + 3) → ℤ) (ch : Channel Bool)
    (out : List Bool) (l : List (Fin (kA + 5 + 3))) (d : SignType) (o : Option Bool)
    (sy : Fin 1 → Option Bool) (mv : Fin 1 → SignType) :
    (fc q ip W P ch out).step (mkA (mvs kA l d) o (some q')) sy mv =
      fc q' ip W (movP l d P) ⟨ch.queryBuffer ++ (sy 0).toList, ch.answer, ch.answerPos + mv 0⟩
        (out ++ o.toList) := by
  refine Config.ext ?_ ?_
  · refine Cfg.ext rfl (by simp [fc, Config.step, Turing.Action.apply, mkA]) ?_ ?_ rfl
    · funext j; simp only [fc, Config.step, Turing.Action.apply, mkA, mvs]; split_ifs <;> rfl
    · funext j; simp only [fc, Config.step, Turing.Action.apply, mkA, mvs, movP]
      split_ifs <;> simp
  · funext c
    have hc : c = 0 := Subsingleton.elim _ _
    subst hc
    rfl

theorem fc_step_noW (q q' : BS R kA SA T w₀) (ip : Fin (x.length + 2))
    (W : Fin (kA + 5 + 3) → ℤ → Option Bool) (P : Fin (kA + 5 + 3) → ℤ) (ch : Channel Bool)
    (out : List Bool) (o : Option Bool) :
    (fc q ip W P ch out).step (mkA (noW kA) o (some q')) noSy noMv = fc q' ip W P ch (out ++ o.toList) := by
  refine Config.ext ?_ ?_
  · refine Cfg.ext rfl (by simp [fc, Config.step, Turing.Action.apply, mkA]) ?_ ?_ rfl
    · funext j; rfl
    · funext j; simp [fc, Config.step, Turing.Action.apply, mkA, noW]
  · funext c
    simp [fc, Config.step, noSy, noMv]

theorem fc_state (q : BS R kA SA T w₀) (ip : Fin (x.length + 2))
    (W : Fin (kA + 5 + 3) → ℤ → Option Bool) (P : Fin (kA + 5 + 3) → ℤ) (ch : Channel Bool)
    (out : List Bool) : (fc q ip W P ch out).tapes.state = some q := rfl

theorem fc_sym (q : BS R kA SA T w₀) (ip : Fin (x.length + 2))
    (W : Fin (kA + 5 + 3) → ℤ → Option Bool) (P : Fin (kA + 5 + 3) → ℤ) (ch : Channel Bool)
    (out : List Bool) (j : Fin (kA + 5 + 3)) :
    (fc q ip W P ch out).tapes.workTapeSymbols j = W j (P j) := rfl

theorem fc_ans (q : BS R kA SA T w₀) (ip : Fin (x.length + 2))
    (W : Fin (kA + 5 + 3) → ℤ → Option Bool) (P : Fin (kA + 5 + 3) → ℤ) (ch : Channel Bool)
    (out : List Bool) : (fc q ip W P ch out).answerSymbols = fun _ => ch.answerSymbol := rfl

/-- One deterministic step from a finisher configuration. -/
theorem law_fc_det (n : ℕ) (q : BS R kA SA T w₀) (ip : Fin (x.length + 2))
    (W : Fin (kA + 5 + 3) → ℤ → Option Bool) (P : Fin (kA + 5 + 3) → ℤ) (ch : Channel Bool)
    (out : List Bool) (s : σ) {a : Turing.Action (kA + 5 + 3) Bool (BS R kA SA T w₀)}
    {sy : Fin 1 → Option Bool} {mv : Fin 1 → SignType}
    (htr : trB R M T w₀ q (fun j => W j (P j)) (fun _ => ch.answerSymbol) false = .step a sy mv)
    (hdet : ∀ bit, trB R M T w₀ q (fun j => W j (P j)) (fun _ => ch.answerSymbol) bit =
      trB R M T w₀ q (fun j => W j (P j)) (fun _ => ch.answerSymbol) false) :
    lawB R M T w₀ O (n + 1) (fc q ip W P ch out) s =
      lawB R M T w₀ O n ((fc q ip W P ch out).step a sy mv) s := by
  unfold lawB
  exact SigabaNeo.law_succ_det _ _ n _ s (fc_state q ip W P ch out)
    (fun bit => by
      change trB R M T w₀ q (fun j => W j (P j)) (fun _ => ch.answerSymbol) bit = _
      rw [hdet bit, htr])

/-- One query step from a finisher configuration. -/
theorem law_fc_query (n : ℕ) (q nx : BS R kA SA T w₀) (ip : Fin (x.length + 2))
    (W : Fin (kA + 5 + 3) → ℤ → Option Bool) (P : Fin (kA + 5 + 3) → ℤ) (ch : Channel Bool)
    (out : List Bool) (s : σ)
    (htr : ∀ bit, trB R M T w₀ q (fun j => W j (P j)) (fun _ => ch.answerSymbol) bit =
      .query 0 nx) :
    lawB R M T w₀ O (n + 1) (fc q ip W P ch out) s =
      (O (0, ch.queryBuffer) s).bind (fun r =>
        lawB R M T w₀ O n (fc nx ip W P ⟨[], r.1, 0⟩ out) r.2) := by
  unfold lawB
  rw [Relay.law_succ_query _ _ n _ s (fc_state q ip W P ch out) (o := 0) (nx := nx)
    (fun bit => htr bit)]
  refine congrArg _ (funext fun r => ?_)
  congr 2
  refine Config.ext rfl ?_
  funext c
  have hc : c = 0 := Subsingleton.elim _ _
  subst hc
  simp [fc, Config.receive]

/-! ### Rewinding -/

theorem movP_const (l : List (Fin (kA + 5 + 3))) (P : Fin (kA + 5 + 3) → ℤ) (z d z' : ℤ)
    (h : z + d = z') :
    movP l d (fun j => if j ∈ l then z else P j) = fun j => if j ∈ l then z' else P j := by
  funext j; by_cases hj : j ∈ l <;> simp [movP, hj, h]

/-- **Rewinding** the tapes of rewind `r` (all heads at `p`), the read tape holding a word of
`ℓ ≥ p` bits (blank exactly off `[0, ℓ)`): `p + 2` steps, the heads at `0`. -/
theorem law_rw (r : Fin 6) (ip : Fin (x.length + 2)) (W : Fin (kA + 5 + 3) → ℤ → Option Bool)
    (P : Fin (kA + 5 + 3) → ℤ) (ch : Channel Bool) (out : List Bool) (s : σ) (ℓ p : ℕ)
    (hp : p ≤ ℓ) (hW : ∀ z : ℤ, W (rwCond kA r) z = none ↔ z < 0 ∨ (ℓ : ℤ) ≤ z)
    (hP : ∀ j ∈ rwTapes kA r, P j = p) (n : ℕ) :
    lawB R M T w₀ O (p + 2 + n) (fc (fS w₀ (.inl (r, false))) ip W P ch out) s =
      lawB R M T w₀ O n (fc (fS w₀ (rwNext r)) ip W
        (fun j => if j ∈ rwTapes kA r then 0 else P j) ch out) s := by
  have hcm := rwCond_mem kA r
  -- the loop of stage `true`
  have loop : ∀ m : ℕ, m ≤ ℓ → ∀ n,
      lawB R M T w₀ O (m + 1 + n) (fc (fS w₀ (.inl (r, true))) ip W
        (fun j => if j ∈ rwTapes kA r then (m : ℤ) - 1 else P j) ch out) s =
      lawB R M T w₀ O n (fc (fS w₀ (rwNext r)) ip W
        (fun j => if j ∈ rwTapes kA r then 0 else P j) ch out) s := by
    intro m
    induction m with
    | zero =>
      intro _ n
      rw [show 0 + 1 + n = n + 1 by omega]
      have hsym : W (rwCond kA r) (if rwCond kA r ∈ rwTapes kA r then ((0 : ℕ) : ℤ) - 1
          else P (rwCond kA r)) = none := by
        rw [if_pos hcm]; exact (hW _).mpr (Or.inl (by simp))
      rw [law_fc_det O n _ ip W _ ch out s (a := mkA (mvs kA (rwTapes kA r) 1) none
        (some (fS w₀ (rwNext r)))) (sy := noSy) (mv := noMv)
        (by simp only [trB, finTr, fS]; rw [if_pos hsym]) (fun _ => rfl), fc_step_mvs,
        movP_const _ _ _ _ 0 (by simp)]
      simp [noSy, noMv]
    | succ m ih =>
      intro hm n
      rw [show m + 1 + 1 + n = (m + 1 + n) + 1 by omega]
      have hsym : ¬ W (rwCond kA r) (if rwCond kA r ∈ rwTapes kA r then (((m + 1 : ℕ) : ℤ) - 1)
          else P (rwCond kA r)) = none := by
        rw [if_pos hcm, hW]; push_cast; omega
      rw [law_fc_det O (m + 1 + n) _ ip W _ ch out s (a := mkA (mvs kA (rwTapes kA r) (-1)) none
        (some (fS w₀ (.inl (r, true))))) (sy := noSy) (mv := noMv)
        (by simp only [trB, finTr, fS]; rw [if_neg hsym]) (fun _ => rfl), fc_step_mvs,
        movP_const _ _ _ _ ((m : ℤ) - 1) (by simp <;> ring)]
      simpa [noSy, noMv] using ih (by omega) n
  rw [show p + 2 + n = (p + 1 + n) + 1 by omega,
    law_fc_det O (p + 1 + n) _ ip W P ch out s (a := mkA (mvs kA (rwTapes kA r) (-1)) none
      (some (fS w₀ (.inl (r, true))))) (sy := noSy) (mv := noMv) rfl (fun _ => rfl), fc_step_mvs]
  have hP' : movP (rwTapes kA r) (((-1 : SignType)) : ℤ) P =
      fun j => if j ∈ rwTapes kA r then (p : ℤ) - 1 else P j := by
    funext j; by_cases hj : j ∈ rwTapes kA r
    · simp [movP, hj, hP j hj]; ring
    · simp [movP, hj]
  rw [hP']
  simpa [noSy, noMv] using loop p hp n

/-! ### Emitting the verdict -/

/-- **The output phases** `6` (output `0`) and `7` (output `1`): one step, then halted. -/
theorem law_out (b : Bool) (ip : Fin (x.length + 2)) (W : Fin (kA + 5 + 3) → ℤ → Option Bool)
    (P : Fin (kA + 5 + 3) → ℤ) (ch : Channel Bool) (s : σ) (n : ℕ) :
    (lawB R M T w₀ O (n + 1) (fc (fS w₀ (.inr (if b then 7 else 6))) ip W P ch []) s).map
        (fun r => (r.1.tapes.output, r.2)) = PMF.pure ([b], s) := by
  unfold lawB
  rcases b with _ | _
  · rw [SigabaNeo.law_succ_det _ _ n _ s (fc_state _ ip W P ch [])
      (action := mkA (noW kA) (some false) none) (symbol := noSy) (move := noMv)
      (fun bit => rfl)]
    rw [SigabaNeo.law_halted _ _ _ _ _ rfl, PMF.pure_map]
    rfl
  · rw [SigabaNeo.law_succ_det _ _ n _ s (fc_state _ ip W P ch [])
      (action := mkA (noW kA) (some true) none) (symbol := noSy) (move := noMv)
      (fun bit => rfl)]
    rw [SigabaNeo.law_halted _ _ _ _ _ rfl, PMF.pure_map]
    rfl

/-! ### Copying `Xm` after `Xp` -/

/-- **The copy phase**: with `Xm = xm` (head at `i`) and `Xp = xp ++ xm.take i` (head at
`|xp| + i`), `|xm| - i + 1` steps append the rest of `xm` to `Xp`, then rewind `1` starts. -/
theorem law_copy (ip : Fin (x.length + 2)) (W : Fin (kA + 5 + 3) → ℤ → Option Bool)
    (P : Fin (kA + 5 + 3) → ℤ) (ch : Channel Bool) (s : σ) (xp xm : List Bool)
    (hXm : W (tXm kA) = tapeOfList xm) :
    ∀ r i, i + r = xm.length → ∀ n,
      lawB R M T w₀ O (r + 1 + n) (fc (fS w₀ (.inr 0)) ip
        (Function.update W (tXp kA) (tapeOfList (xp ++ xm.take i)))
        (Function.update (Function.update P (tXp kA) ((xp.length + i : ℕ) : ℤ)) (tXm kA)
          (i : ℤ)) ch []) s =
      lawB R M T w₀ O n (fc (fS w₀ (.inl (1, false))) ip
        (Function.update W (tXp kA) (tapeOfList (xp ++ xm)))
        (Function.update (Function.update P (tXp kA) ((xp.length + xm.length : ℕ) : ℤ)) (tXm kA)
          (xm.length : ℤ)) ch []) s := by
  have hne : tXm kA ≠ tXp kA := by simp [tXm, tXp, Fin.ext_iff]
  intro r
  induction r with
  | zero =>
    intro i hi n
    have hi' : i = xm.length := by omega
    subst hi'
    rw [show 0 + 1 + n = n + 1 by omega]
    have hsym : (Function.update W (tXp kA) (tapeOfList (xp ++ xm.take xm.length))) (tXm kA)
        ((Function.update (Function.update P (tXp kA) ((xp.length + xm.length : ℕ) : ℤ)) (tXm kA)
          (xm.length : ℤ)) (tXm kA)) = none := by
      rw [Function.update_of_ne hne, hXm, Function.update_self]
      exact (tapeOfList_eq_none_iff _ _).mpr (Or.inr le_rfl)
    rw [law_fc_det O n _ ip _ _ ch [] s (a := mkA (noW kA) none (some (fS w₀ (.inl (1, false)))))
      (sy := noSy) (mv := noMv) (by simp only [trB, finTr, fS, opTr_0, opTr_1, opTr_2, opTr_3, opTr_4, opTr_5, opTr_6, opTr_7]; rw [hsym] <;> try simp) (fun _ => rfl),
      fc_step_noW]
    simp
  | succ r ih =>
    intro i hi n
    have hlt : i < xm.length := by omega
    rw [show r + 1 + 1 + n = (r + 1 + n) + 1 by omega]
    have hsym : (Function.update W (tXp kA) (tapeOfList (xp ++ xm.take i))) (tXm kA)
        ((Function.update (Function.update P (tXp kA) ((xp.length + i : ℕ) : ℤ)) (tXm kA)
          (i : ℤ)) (tXm kA)) = some xm[i] := by
      rw [Function.update_of_ne hne, hXm, Function.update_self]
      simp [List.getElem?_eq_getElem hlt]
    rw [law_fc_det O (r + 1 + n) _ ip _ _ ch [] s (a := mkA (cpW kA xm[i]) none
      (some (fS w₀ (.inr 0)))) (sy := noSy) (mv := noMv)
      (by simp only [trB, finTr, fS, opTr_0, opTr_1, opTr_2, opTr_3, opTr_4, opTr_5, opTr_6, opTr_7]; rw [hsym] <;> try simp) (fun _ => rfl)]
    have e := ih (i + 1) (by omega) n
    convert e using 3
    refine Config.ext ?_ ?_
    · refine Cfg.ext rfl (by simp [fc, Config.step, Turing.Action.apply, mkA]) ?_ ?_
        (by simp [fc, Config.step, Turing.Action.apply, mkA])
      · funext j
        simp only [fc, Config.step, Turing.Action.apply, mkA, cpW]
        by_cases hj : j = tXp kA
        · subst hj
          simp only [ite_true, Function.update_self, Function.update_of_ne hne.symm]
          rw [List.take_succ_eq_append_getElem hlt, ← List.append_assoc, tapeOfList_append_single]
          simp only [List.length_append, List.length_take, Nat.cast_add]
          congr 2
          omega
        · by_cases hj' : j = tXm kA
          · subst hj'; simp [hne]
          · simp [hj, hj', Function.update_of_ne hj, Function.update_of_ne hj']
      · funext j
        simp only [fc, Config.step, Turing.Action.apply, mkA, cpW]
        by_cases hj : j = tXp kA
        · subst hj; simp [Function.update_of_ne hne.symm]; omega
        · by_cases hj' : j = tXm kA
          · subst hj'; simp [hne]
          · simp [hj, hj', Function.update_of_ne hj, Function.update_of_ne hj']
    · funext c; simp [fc, Config.step, noSy, noMv]

/-! ### Writing the query and comparing the answer -/

/-- **The write phase**: with `Xp = xx` (head at `i`) and the channel buffer `xx.take i`,
`|xx| - i + 1` steps write the rest of `xx` and query it; rewind `5` starts. -/
theorem law_write (ip : Fin (x.length + 2)) (W : Fin (kA + 5 + 3) → ℤ → Option Bool)
    (P : Fin (kA + 5 + 3) → ℤ) (ans0 : List Bool) (p0 : ℤ) (s : σ) (xx : List Bool)
    (hXp : W (tXp kA) = tapeOfList xx) :
    ∀ r i, i + r = xx.length → ∀ n,
      lawB R M T w₀ O (r + 1 + n) (fc (fS w₀ (.inr 4)) ip W (Function.update P (tXp kA) (i : ℤ))
        ⟨xx.take i, ans0, p0⟩ []) s =
      (O (0, xx) s).bind (fun r' => lawB R M T w₀ O n (fc (fS w₀ (.inl (5, false))) ip W
        (Function.update P (tXp kA) (xx.length : ℤ)) ⟨[], r'.1, 0⟩ []) r'.2) := by
  intro r
  induction r with
  | zero =>
    intro i hi n
    have hi' : i = xx.length := by omega
    subst hi'
    rw [show 0 + 1 + n = n + 1 by omega]
    have hsym : W (tXp kA) ((Function.update P (tXp kA) (xx.length : ℤ)) (tXp kA)) = none := by
      rw [Function.update_self, hXp]; exact (tapeOfList_eq_none_iff _ _).mpr (Or.inr le_rfl)
    rw [law_fc_query O n _ (fS w₀ (.inl (5, false))) ip W _ _ [] s
      (fun bit => by simp only [trB, finTr, fS, opTr_0, opTr_1, opTr_2, opTr_3, opTr_4, opTr_5, opTr_6, opTr_7]; rw [hsym] <;> try simp)]
    simp
  | succ r ih =>
    intro i hi n
    have hlt : i < xx.length := by omega
    rw [show r + 1 + 1 + n = (r + 1 + n) + 1 by omega]
    have hsym : W (tXp kA) ((Function.update P (tXp kA) (i : ℤ)) (tXp kA)) = some xx[i] := by
      rw [Function.update_self, hXp]; simp [List.getElem?_eq_getElem hlt]
    rw [law_fc_det O (r + 1 + n) _ ip W _ _ [] s (a := mkA (mvs kA [tXp kA] 1) none
      (some (fS w₀ (.inr 4)))) (sy := fun _ => some xx[i]) (mv := noMv)
      (by simp only [trB, finTr, fS, opTr_0, opTr_1, opTr_2, opTr_3, opTr_4, opTr_5, opTr_6, opTr_7]; rw [hsym] <;> try simp) (fun _ => rfl), fc_step_mvs]
    have e := ih (i + 1) (by omega) n
    have hP' : movP [tXp kA] ((1 : SignType) : ℤ) (Function.update P (tXp kA) (i : ℤ)) =
        Function.update P (tXp kA) ((i + 1 : ℕ) : ℤ) := by
      funext j; unfold movP; by_cases hj : j = tXp kA
      · subst hj; simp
      · simp [hj, Function.update_of_ne hj]
    have hch : (⟨xx.take i ++ (some xx[i]).toList, ans0, p0 + ((noMv 0 : SignType) : ℤ)⟩ :
        Channel Bool) = ⟨xx.take (i + 1), ans0, p0⟩ := by
      rw [List.take_succ_eq_append_getElem hlt]
      simp [noMv]
    rw [hP', hch, Option.toList_none, List.append_nil]
    exact e

/-- **The compare phase**: with the answer `a` (head at `i`) and `Vt = v` (head at `i`), at
most `|v| - i + 1` steps reach the output phase with the verdict `a.drop i = v.drop i`. -/
theorem law_cmp (ip : Fin (x.length + 2)) (W : Fin (kA + 5 + 3) → ℤ → Option Bool)
    (P : Fin (kA + 5 + 3) → ℤ) (s : σ) (a v : List Bool) (hVt : W (tVt kA) = tapeOfList v) :
    ∀ r i, i + r = v.length → ∃ k ≤ r, ∀ n,
      lawB R M T w₀ O (k + 1 + n) (fc (fS w₀ (.inr 5)) ip W (Function.update P (tVt kA) (i : ℤ))
        ⟨[], a, i⟩ []) s =
      lawB R M T w₀ O n (fc (fS w₀ (.inr (if a.drop i = v.drop i then 7 else 6))) ip W
        (Function.update P (tVt kA) ((i + k : ℕ) : ℤ)) ⟨[], a, ((i + k : ℕ) : ℤ)⟩ []) s := by
  have hsymA : ∀ i : ℕ, (⟨[], a, (i : ℤ)⟩ : Channel Bool).answerSymbol = a[i]? := by
    intro i; simp [Channel.answerSymbol]
  have hsymV : ∀ i : ℕ, W (tVt kA) ((Function.update P (tVt kA) (i : ℤ)) (tVt kA)) = v[i]? := by
    intro i; rw [Function.update_self, hVt]; simp
  -- a step that stops with the verdict `c`
  have stop : ∀ (i : ℕ) (c : Bool) (hc : c = decide (a.drop i = v.drop i))
      (htr : trB R M T w₀ (fS w₀ (.inr 5)) (fun j => W j (Function.update P (tVt kA) (i : ℤ) j))
        (fun _ => (⟨[], a, (i : ℤ)⟩ : Channel Bool).answerSymbol) false =
        .step (mkA (noW kA) none (some (fS w₀ (.inr (if c then 7 else 6))))) noSy noMv) (n : ℕ),
      lawB R M T w₀ O (0 + 1 + n) (fc (fS w₀ (.inr 5)) ip W (Function.update P (tVt kA) (i : ℤ))
        ⟨[], a, i⟩ []) s =
      lawB R M T w₀ O n (fc (fS w₀ (.inr (if a.drop i = v.drop i then 7 else 6))) ip W
        (Function.update P (tVt kA) ((i + 0 : ℕ) : ℤ)) ⟨[], a, ((i + 0 : ℕ) : ℤ)⟩ []) s := by
    intro i c hc htr n
    rw [show 0 + 1 + n = n + 1 by omega, law_fc_det O n _ ip W _ _ [] s htr (fun _ => rfl),
      fc_step_noW]
    subst hc
    by_cases hd : a.drop i = v.drop i <;> simp [hd]
  intro r
  induction r with
  | zero =>
    intro i hi
    refine ⟨0, le_rfl, fun n => ?_⟩
    have hv : v[i]? = none := List.getElem?_eq_none (by omega)
    by_cases ha : a[i]? = none
    · have hd : a.drop i = v.drop i := by
        rw [List.drop_eq_nil_of_le (by simpa using ha), List.drop_eq_nil_of_le (by omega)]
      refine stop i true (by simp [hd]) ?_ n
      simp only [trB, finTr, fS, opTr_5]; rw [hsymA, hsymV]; simp [ha, hv]
    · have hd : ¬ a.drop i = v.drop i := by
        rw [List.drop_eq_nil_of_le (as := v) (by omega)]
        intro h
        exact ha (List.getElem?_eq_none (by simpa using List.drop_eq_nil_iff.mp h))
      refine stop i false (by simp [hd]) ?_ n
      simp only [trB, finTr, fS, opTr_5]; rw [hsymA, hsymV]; simp [hv]
      intro h; exact absurd (List.getElem?_eq_none h) ha
  | succ r ih =>
    intro i hi
    have hlt : i < v.length := by omega
    have hv : v[i]? = some v[i] := List.getElem?_eq_getElem hlt
    by_cases ha : a[i]? = some v[i]
    · obtain ⟨k, hk, hrun⟩ := ih (i + 1) (by omega)
      have hai : i < a.length := by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at ha; cases ha
      have hav : a[i] = v[i] := by rw [List.getElem?_eq_getElem hai] at ha; exact Option.some.inj ha
      have hd : (a.drop i = v.drop i) ↔ (a.drop (i + 1) = v.drop (i + 1)) := by
        have e1 := List.drop_eq_getElem_cons hai
        have e2 := List.drop_eq_getElem_cons hlt
        rw [e1, e2, hav, List.cons.injEq, eq_self_iff_true, true_and]
      refine ⟨k + 1, by omega, fun n => ?_⟩
      rw [show k + 1 + 1 + n = (k + 1 + n) + 1 by omega]
      rw [law_fc_det O (k + 1 + n) _ ip W _ _ [] s (a := mkA (mvs kA [tVt kA] 1) none
        (some (fS w₀ (.inr 5)))) (sy := noSy) (mv := fun _ => 1)
        (by simp only [trB, finTr, fS, opTr_5]; rw [hsymA, hsymV]; simp [ha, hv])
        (fun _ => rfl), fc_step_mvs]
      have hP' : movP [tVt kA] ((1 : SignType) : ℤ) (Function.update P (tVt kA) (i : ℤ)) =
          Function.update P (tVt kA) ((i + 1 : ℕ) : ℤ) := by
        funext j; unfold movP; by_cases hj : j = tVt kA
        · subst hj; simp
        · simp [hj, Function.update_of_ne hj]
      have hch : (⟨[] ++ (noSy 0).toList, a, ((i : ℕ) : ℤ) + (((fun _ => 1 : Fin 1 → SignType) 0 :
          SignType) : ℤ)⟩ : Channel Bool) = ⟨[], a, ((i + 1 : ℕ) : ℤ)⟩ := by
        simp [noSy]
      rw [hP', hch, Option.toList_none, List.append_nil, hrun n,
        show i + 1 + k = i + (k + 1) by omega]
      simp only [hd]
    · refine ⟨0, by omega, fun n => ?_⟩
      have hd : ¬ a.drop i = v.drop i := by
        intro h
        apply ha
        have := congrArg (fun l => l[0]?) h
        simpa [hv] using this
      refine stop i false (by simp [hd]) ?_ n
      simp only [trB, finTr, fS, opTr_5]; rw [hsymA, hsymV]; simp [hv]
      intro h; exact absurd h ha

end FinSteps

end Foundations.TRelay
