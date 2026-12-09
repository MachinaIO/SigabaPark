import Definitions.Def_Foundations_SchnorrID_SimMachRen
import SigabaNeoStd.Machines.Compose.DigitPrep

/-!
# Schnorr identification: the closed simulator machine

Support for `Foundations.SchnorrID.machSim_exists` (Boneh–Shoup v0.6, proof of Theorem 19.1,
pp. 757–760). The closed fair-coin machine `simN A ℓ Tc full` simulating the impersonator
`A : Machine 3` step by step, with the direct-attack challenger's answers computed inside
(the oracle-free specification `MachSim`, `Def_Foundations_SchnorrID_SimMach`). No group
arithmetic: the answers are `[]`, except the attempt answer `encodeTuple [unary 0, c]`, and at the
first well-formed verifier finish `w = false :: frame z` the machine writes `encodeTuple [c, z]`
and halts.

## Tapes (`kA + 6`, `kA = A.tapes`)

* `0, …, kA - 1`: `A`'s work tapes (and the tracks of the digit counter of the preparation);
* `kA` (`trk`): the last counter track; `kA + 1` (`inp`): the **input mirror**: cell `-j` holds
  `inA[j]` (written leftwards), the head at `1 - ip` for `A`'s input head `ip`; `kA + 2` (`flg`):
  the preparation's flag (unused afterwards);
* `kA + 3` (`buf`): the query buffer of `A`'s channel `2` (cells `0, …`, head at its end);
* `kA + 4` (`chl`): the challenge `c` (cells `0, …, ℓ - 1`);
* `kA + 5` (`ans`): the attempt answer `encodeTuple [unary 0, c] = false :: frame c` while it is
  `A`'s channel-`1` answer (cells `0, …`, head at `A`'s answer head).

## Control (`NS A ℓ Tc`)

* `start`: the first step draws `A`'s first coin `b` and remembers it;
* `prep b d` (`d` a state of the core's digit-counter preparation `Compose.DigitPrep.dprepTM kA Tc`):
  writes `Tc + 1` cells `true` leftwards from `0` on `inp` (`Tc + 1 = min (4λ + 1) (A.time + 1)`);
* `suf b j` (`j < 8`): if `full` (the whole input fits), writes `false, false, frame y` (`y` the
  machine's own input, `vk`) further leftwards, then rewinds `inp` to cell `0`;
* `sim q sd μ ob`: `A` in state `q`; `sd`: on which side of the input a blank of `inp` lies (`true`:
  the left end); `μ = (post, x)`: before the attempt `x` is the flag "impersonation begun", after it
  whether the attempt answer is still `A`'s channel-`1` answer; `ob`: a stored coin (only `A`'s
  first step). One step of `A` is one step of `simN` (the input mirror read and moved, `A`'s work
  tapes, channel `2`'s buffer, channel `1`'s answer head), or a query:
  - before the attempt: channel `0` sets the flag; channel `1` without the flag continues; channel
    `1` with the flag is **the attempt**: `draw nx sd 0` (the stopping states); channel `2` erases
    the buffer (phases `0, 1`);
  - after the attempt: channel `0` continues, channel `1` drops the attempt answer, channel `2`
    parses the buffer (phases `8 – 14`): `false :: frame z` is accepted (then phases `15 – 22`
    write `frame c ++ frame z` on the output and halt), anything else erases the buffer;
* `draw nx sd i` (`i ≤ ℓ`): `ℓ` coin steps write `c` on `chl`; then phases `2 – 7` write
  `false :: frame c` on `ans` and rewind it;
* `ph j ob (nx, sd, μ)` (`j < 23`): the deterministic phases, `ob` a stored bit.
-/

namespace Foundations
namespace SchnorrID
namespace SimN

open SigabaNeo Cslib Turing MultiTapeMachine
open Compose.DigitPrep (DState dAct)

variable (A : Machine 3) (ℓ Tc : ℕ)

/-- The context kept through the phases of a query: `A`'s next state, the side bit, the mode. -/
abbrev Ctx : Type := Fin A.states × Bool × (Bool × Bool)

/-- The control states. -/
abbrev NS : Type :=
  Unit ⊕ (Bool × (DState A.tapes Tc ⊕ Fin 8)) ⊕
    (Fin A.states × Bool × (Bool × Bool) × Option Bool) ⊕ (Fin A.states × Bool × Fin (ℓ + 1)) ⊕
    (Fin 23 × Option Bool × Ctx A)

variable {A ℓ Tc}

def sStart : NS A ℓ Tc := .inl ()
def sPrep (b : Bool) (d : DState A.tapes Tc) : NS A ℓ Tc := .inr (.inl (b, .inl d))
def sSuf (b : Bool) (j : Fin 8) : NS A ℓ Tc := .inr (.inl (b, .inr j))
def sSim (q : Fin A.states) (sd : Bool) (μ : Bool × Bool) (ob : Option Bool) : NS A ℓ Tc :=
  .inr (.inr (.inl (q, sd, μ, ob)))
def sDraw (q : Fin A.states) (sd : Bool) (i : Fin (ℓ + 1)) : NS A ℓ Tc :=
  .inr (.inr (.inr (.inl (q, sd, i))))
def sPh (j : Fin 23) (ob : Option Bool) (cx : Ctx A) : NS A ℓ Tc :=
  .inr (.inr (.inr (.inr (j, ob, cx))))

/-! ### Tapes -/

/-- The number of tapes. -/
abbrev nT (kA : ℕ) : ℕ := kA + 6

def tTrk (kA : ℕ) : Fin (nT kA) := ⟨kA, by simp only [nT]; omega⟩
def tInp (kA : ℕ) : Fin (nT kA) := ⟨kA + 1, by simp only [nT]; omega⟩
def tFlg (kA : ℕ) : Fin (nT kA) := ⟨kA + 2, by simp only [nT]; omega⟩
def tBuf (kA : ℕ) : Fin (nT kA) := ⟨kA + 3, by simp only [nT]; omega⟩
def tChl (kA : ℕ) : Fin (nT kA) := ⟨kA + 4, by simp only [nT]; omega⟩
def tAns (kA : ℕ) : Fin (nT kA) := ⟨kA + 5, by simp only [nT]; omega⟩

/-- A work-tape action on one tape only. -/
def on1 {kA : ℕ} (j : Fin (nT kA)) (s : Option (Option Bool)) (d : SignType) :
    Fin (nT kA) → Option (Option Bool) × SignType :=
  fun i => if i = j then (s, d) else (none, 0)

/-- A work-tape action on two tapes. -/
def on2 {kA : ℕ} (j : Fin (nT kA)) (s : Option (Option Bool)) (d : SignType) (j' : Fin (nT kA))
    (s' : Option (Option Bool)) (d' : SignType) :
    Fin (nT kA) → Option (Option Bool) × SignType :=
  fun i => if i = j then (s, d) else if i = j' then (s', d') else (none, 0)

/-- No work-tape action. -/
def noW {kA : ℕ} : Fin (nT kA) → Option (Option Bool) × SignType := fun _ => (none, 0)

/-- An instruction with input move `m`, work-tape action `W`, output `o` and successor `q`. -/
def ins {kA : ℕ} {S : Type} (m : SignType) (W : Fin (nT kA) → Option (Option Bool) × SignType)
    (o : Option Bool) (q : Option S) : MultiTapeMachine.Action (nT kA) Bool S Empty :=
  .step ⟨m, W, o, q⟩ (fun e => e.elim) (fun e => e.elim)

/-! ### The simulation step -/

/-- The move of the input mirror for `A`'s input move `m`, reading `s` with the side bit `sd`:
the mirror moves opposite to `A`'s head, except at the end `A`'s head is clamped at. -/
def inpMove (m : SignType) (s : Option Bool) (sd : Bool) : SignType :=
  if m = 1 then (if s = none ∧ sd = false then 0 else -1)
  else if m = -1 then (if s = none ∧ sd = true then 0 else 1) else 0

/-- The new side bit. -/
def newSd (m : SignType) (sd : Bool) : Bool :=
  if m = 1 then false else if m = -1 then true else sd

/-- The work-tape action simulating `A`'s action `a` (with the query symbol `s2` of channel `2`
and the answer move `m1` of channel `1`, applied when `live`). -/
def simW (a : Turing.Action A.tapes Bool (Fin A.states)) (s : Option Bool) (sd : Bool)
    (s2 : Option Bool) (m1 : SignType) (live : Bool) :
    Fin (nT A.tapes) → Option (Option Bool) × SignType := fun i =>
  if h : i.val < A.tapes then a.workTapes ⟨i.val, h⟩
  else if i = tInp A.tapes then (none, inpMove a.inputTape s sd)
  else if i = tBuf A.tapes then (s2.map some, if s2.isSome then 1 else 0)
  else if i = tAns A.tapes then (none, if live then m1 else 0)
  else (none, 0)

/-- The successor after a query of `A` on channel `o` (next state `nx`). -/
def qNext (o : Fin 3) (nx : Fin A.states) (sd : Bool) (μ : Bool × Bool) : NS A ℓ Tc :=
  if μ.1 = false then
    (if o = 0 then sSim nx sd (false, true) none
     else if o = 1 then (if μ.2 then sDraw nx sd 0 else sSim nx sd μ none)
     else sPh 0 none (nx, sd, μ))
  else
    (if o = 0 then sSim nx sd μ none
     else if o = 1 then sSim nx sd (true, false) none
     else sPh 8 none (nx, sd, μ))

/-- The instruction of a simulation state. -/
def simTr (q : Fin A.states) (sd : Bool) (μ : Bool × Bool) (b : Bool)
    (w : Fin (nT A.tapes) → Option Bool) : MultiTapeMachine.Action (nT A.tapes) Bool (NS A ℓ Tc) Empty :=
  let live := μ.1 && μ.2
  let s := w (tInp A.tapes)
  match A.machine.tr q s (fun i => w ⟨i.val, by have := i.isLt; simp only [nT]; omega⟩)
      (fun o => if o = 1 ∧ live = true then w (tAns A.tapes) else none) b with
  | .step a sy mv => ins 0 (simW a s sd (sy 2) (mv 1) live) none
      (a.state.map fun q' => sSim q' (newSd a.inputTape sd) μ none)
  | .query o nx => ins 0 noW none (some (qNext o nx sd μ))

/-! ### The phases -/

/-- The instruction of the deterministic phase `j` (stored bit `ob`, context `cx`), reading `w`. -/
def phTr (j : Fin 23) (ob : Option Bool) (cx : Ctx A) (w : Fin (nT A.tapes) → Option Bool) :
    MultiTapeMachine.Action (nT A.tapes) Bool (NS A ℓ Tc) Empty :=
  let B := tBuf A.tapes
  let C := tChl A.tapes
  let An := tAns A.tapes
  let go (j' : Fin 23) (ob' : Option Bool) : Option (NS A ℓ Tc) := some (sPh j' ob' cx)
  let back : Option (NS A ℓ Tc) := some (sSim cx.1 cx.2.1 cx.2.2 none)
  match j.val with
  -- erase the buffer: step left, then erase leftwards up to the blank, step right
  | 0 => ins 0 (on1 B none (-1)) none (go 1 none)
  | 1 => if w B = none then ins 0 (on1 B none 1) none back
         else ins 0 (on1 B (some none) (-1)) none (go 1 none)
  -- install the attempt answer: rewind `chl`
  | 2 => ins 0 (on1 C none (-1)) none (go 3 none)
  | 3 => if w C = none then ins 0 (on1 C none 1) none (go 4 none)
         else ins 0 (on1 C none (-1)) none (go 3 none)
  -- write `false`, then `true, v` per bit of `c`, then `false`, then rewind `ans`
  | 4 => ins 0 (on1 An (some (some false)) 1) none (go 5 none)
  | 5 => match w C with
         | some v => ins 0 (on1 An (some (some true)) 1) none (go 6 (some v))
         | none => ins 0 (on1 An (some (some false)) (-1)) none (go 7 none)
  | 6 => ins 0 (on2 An (some ob) 1 C none 1) none (go 5 none)
  | 7 => if w An = none then ins 0 (on1 An none 1) none (some (sSim cx.1 cx.2.1 (true, true) none))
         else ins 0 (on1 An none (-1)) none (go 7 none)
  -- parse the buffer: rewind it
  | 8 => ins 0 (on1 B none (-1)) none (go 9 none)
  | 9 => if w B = none then ins 0 (on1 B none 1) none (go 10 none)
         else ins 0 (on1 B none (-1)) none (go 9 none)
  -- the automaton of `false :: frame z`
  | 10 => if w B = some false then ins 0 (on1 B none 1) none (go 11 none)
          else ins 0 noW none (go 14 none)
  | 11 => match w B with
          | some true => ins 0 (on1 B none 1) none (go 12 none)
          | some false => ins 0 (on1 B none 1) none (go 13 none)
          | none => ins 0 noW none (go 14 none)
  | 12 => match w B with
          | some _ => ins 0 (on1 B none 1) none (go 11 none)
          | none => ins 0 noW none (go 14 none)
  | 13 => if w B = none then ins 0 noW none (go 15 none) else ins 0 noW none (go 14 none)
  -- rejected: to the end of the buffer, then erase it
  | 14 => if w B = none then ins 0 noW none (go 0 none) else ins 0 (on1 B none 1) none (go 14 none)
  -- accepted: rewind `chl`, write `frame c`
  | 15 => ins 0 (on1 C none (-1)) none (go 16 none)
  | 16 => if w C = none then ins 0 (on1 C none 1) none (go 17 none)
          else ins 0 (on1 C none (-1)) none (go 16 none)
  | 17 => match w C with
          | some v => ins 0 noW (some true) (go 18 (some v))
          | none => ins 0 noW (some false) (go 19 none)
  | 18 => ins 0 (on1 C none 1) ob (go 17 none)
  -- rewind the buffer, skip its first cell, copy the rest (`frame z`), halt
  | 19 => ins 0 (on1 B none (-1)) none (go 20 none)
  | 20 => if w B = none then ins 0 (on1 B none 1) none (go 21 none)
          else ins 0 (on1 B none (-1)) none (go 20 none)
  | 21 => ins 0 (on1 B none 1) none (go 22 none)
  | _ => match w B with
         | some v => ins 0 (on1 B none 1) (some v) (go 22 none)
         | none => ins 0 noW none none

/-- The instruction of a drawing state: `ℓ` coins written on `chl`, then the answer phases. -/
def drawTr (q : Fin A.states) (sd : Bool) (i : Fin (ℓ + 1)) (b : Bool) :
    MultiTapeMachine.Action (nT A.tapes) Bool (NS A ℓ Tc) Empty :=
  if h : i.val < ℓ then
    ins 0 (on1 (tChl A.tapes) (some (some b)) 1) none (some (sDraw q sd ⟨i.val + 1, by omega⟩))
  else ins 0 noW none (some (sPh 2 none (q, sd, (true, true))))

/-! ### The preparation -/

/-- The preparation's action on the first `kA + 3` tapes, extended to all tapes. -/
def extW (W : Fin (A.tapes + 3) → Option (Option Bool) × SignType) :
    Fin (nT A.tapes) → Option (Option Bool) × SignType :=
  fun i => if h : i.val < A.tapes + 3 then W ⟨i.val, h⟩ else (none, 0)

/-- The instruction of a state of the preparation. -/
def prepTr (b : Bool) (d : DState A.tapes Tc) (full : Bool) (w : Fin (nT A.tapes) → Option Bool) :
    MultiTapeMachine.Action (nT A.tapes) Bool (NS A ℓ Tc) Empty :=
  let a := dAct A.tapes Tc d (fun i => w ⟨i.val, by have := i.isLt; simp only [nT]; omega⟩)
  ins 0 (extW a.workTapes) none
    (some (match a.state with
      | some d' => sPrep b d'
      | none => sSuf b (if full then 0 else 7)))

/-- The instruction of a state of the suffix: `false, false, frame y` leftwards, then rewind. -/
def sufTr (b : Bool) (j : Fin 8) (x : Option Bool) (w : Fin (nT A.tapes) → Option Bool) :
    MultiTapeMachine.Action (nT A.tapes) Bool (NS A ℓ Tc) Empty :=
  let I := tInp A.tapes
  match j.val with
  | 0 => ins 0 (on1 I none (-1)) none (some (sSuf b 1))
  | 1 => ins 0 (on1 I none (-1)) none (some (sSuf b 2))
  | 2 => ins 0 (on1 I (some (some false)) (-1)) none (some (sSuf b 3))
  | 3 => ins 0 (on1 I (some (some false)) (-1)) none (some (sSuf b 4))
  | 4 => match x with
         | some v => ins 0 (on1 I (some (some true)) (-1)) none (some (sSuf b (if v then 6 else 5)))
         | none => ins 0 (on1 I (some (some false)) 0) none (some (sSuf b 7))
  | 5 => ins 1 (on1 I (some (some false)) (-1)) none (some (sSuf b 4))
  | 6 => ins 1 (on1 I (some (some true)) (-1)) none (some (sSuf b 4))
  | _ => if w I = none then
           ins 0 (on1 I none (-1)) none (some (sSim A.machine.initial false (false, false) (some b)))
         else ins 0 (on1 I none 1) none (some (sSuf b 7))

/-! ### The machine -/

variable (A ℓ Tc) in
/-- **The closed simulator** of `A` with challenges of `ℓ` bits, a prepared input prefix of
`Tc + 1` cells and `full` telling whether the whole input is written. -/
def simN (full : Bool) : MultiTapePTM (nT A.tapes) Bool (NS A ℓ Tc) where
  initial := sStart
  tr q x w _ := fun b =>
    match q with
    | .inl () => ins 0 noW none (some (sPrep b (.inl 0)))
    | .inr (.inl (b0, .inl d)) => prepTr b0 d full w
    | .inr (.inl (b0, .inr j)) => sufTr b0 j x w
    | .inr (.inr (.inl (q, sd, μ, ob))) => simTr q sd μ (ob.getD b) w
    | .inr (.inr (.inr (.inl (q, sd, i)))) => drawTr q sd i b
    | .inr (.inr (.inr (.inr (j, ob, cx)))) => phTr j ob cx w

/-- The stopping states: the first drawing state. -/
def stopN : NS A ℓ Tc → Bool
  | .inr (.inr (.inr (.inl (_, _, i)))) => decide (i.val = 0)
  | _ => false

end SimN
end SchnorrID
end Foundations
