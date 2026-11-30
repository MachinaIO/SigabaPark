import Definitions.Def_Foundations_SchnorrID_SimN
import Definitions.Def_Foundations_StopSim_Steps

/-!
# Schnorr identification: the tape layout of the closed simulator

Support for `Foundations.SchnorrID.machSim_exists` (Boneh–Shoup v0.6, proof of Theorem 19.1).
The words and tapes the closed simulator `SimN.simN` (`Def_Foundations_SchnorrID_SimN`) keeps,
and its clock:

* `mirL y Tc full`: the word on the input mirror (read leftwards from cell `0`): `Tc + 1` bits
  `true`, then, if `full`, `false, false, frame y` — with `Tc + 1 = 4λ + 1` this is
  `inA = encodeTuple [paramsWord p, y]` (`mirL_full`); `mirT L`: the tape holding `L` leftwards
  (cell `-j` holds `L[j]`);
* `ansW c = false :: frame c = encodeTuple [unary 0, c]` (`ansW_eq`): the attempt answer;
* `initF`, `initP`: the tapes and heads after the preparation (`A`'s work tapes blank, the mirror,
  the preparation's flag);
* `Tsim`: the clock.
-/

namespace Foundations
namespace SchnorrID
namespace SimN

open SigabaNeo Cslib Turing MultiTapeMachine StopSim

/-- The word on the input mirror. -/
def mirL (y : List Bool) (Tc : ℕ) (full : Bool) : List Bool :=
  if full then List.replicate (Tc + 1) true ++ [false, false] ++ MultiTapeTM.frame y
  else List.replicate (Tc + 1) true

/-- A word written leftwards from cell `0`. -/
def mirT (L : List Bool) : ℤ → Option Bool := fun p => if p ≤ 0 then L[(-p).toNat]? else none

/-- The attempt answer `(j, c)` with `j = 0`. -/
def ansW (c : List Bool) : List Bool := false :: MultiTapeTM.frame c

theorem frame_nil : MultiTapeTM.frame [] = [false] := rfl

theorem ansW_eq (c : List Bool) : ansW c = encodeTuple [unary 0, c] := by
  simp [ansW, encodeTuple, unary, frame_nil]

theorem flatMap_rep (n : ℕ) :
    (List.replicate n true).flatMap (fun b => [true, b]) = List.replicate (2 * n) true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      List.replicate_succ, List.replicate_succ]
    rfl

theorem frame_rep (n : ℕ) :
    MultiTapeTM.frame (List.replicate n true) = List.replicate (2 * n) true ++ [false] := by
  rw [MultiTapeTM.frame, flatMap_rep]

theorem mirL_full (p : ID.Params) (y : List Bool) (Tc : ℕ) (h : Tc + 1 = 4 * p.secBits + 1) :
    mirL y Tc true = encodeTuple [ID.paramsWord p, y] := by
  have h1 : ID.paramsWord p = List.replicate (2 * p.secBits) true ++ [false] := by
    simp only [ID.paramsWord, encodeTuple, MultiTapeTM.encList_cons, MultiTapeTM.encList_nil,
      Function.comp_apply, MultiTapeTM.encBits_apply, List.append_nil, unary, frame_rep]
  have h2 : MultiTapeTM.frame (List.replicate (2 * p.secBits) true ++ [false]) =
      List.replicate (4 * p.secBits + 1) true ++ [false, false] := by
    rw [MultiTapeTM.frame, List.flatMap_append, flatMap_rep, show 4 * p.secBits + 1 =
      2 * (2 * p.secBits) + 1 by ring, List.replicate_succ']
    simp
  simp only [mirL, ite_true, encodeTuple, MultiTapeTM.encList_cons, MultiTapeTM.encList_nil,
    Function.comp_apply, MultiTapeTM.encBits_apply, List.append_nil, h1, h2, h]

/-- The tapes after the preparation. -/
def initF (kA : ℕ) (y : List Bool) (Tc : ℕ) (full : Bool) : Fin (nT kA) → ℤ → Option Bool :=
  fun i => if i = tInp kA then mirT (mirL y Tc full)
    else if i = tFlg kA then Compose.flagTape else fun _ => none

/-- The heads after the preparation. -/
def initP (kA : ℕ) : Fin (nT kA) → ℤ := fun _ => 0

/-- The length of the preparation (an upper bound). -/
noncomputable def initT (kA Tc w : ℕ) : ℕ := Compose.DigitPrep.dprepTime kA Tc + Tc + 4 * w + 20

/-- **The clock** of the simulator. -/
noncomputable def Tsim (A : Machine 3) (ℓ Tc w : ℕ) : ℕ :=
  initT A.tapes Tc w + 8 * A.time + 9 * ℓ + 80

/-! ### The phase specifications (proved in separate files) -/

variable (A : Machine 3) (ℓ Tc : ℕ) (full : Bool)

/-- **The preparation**: the first step (any coin `b`) and the coin-independent preparation lead
to the simulation of `A`'s initial state with the stored coin `b`, `A`'s work tapes blank, the
input mirror and the preparation's flag written, all heads at `0`. -/
def InitRuns (y : List Bool) : Prop :=
  ∀ b : Bool, ∃ (m : ℕ) (ipN : Fin (y.length + 2)), m + 1 ≤ initT A.tapes Tc y.length ∧
    DetPath (simN A ℓ Tc full) stopN m
      (stepB (simN A ℓ Tc full) b ((simN A ℓ Tc full).initialConfig y))
      (ncfg (some (sSim A.machine.initial false (false, false) (some b))) ipN
        (initF A.tapes y Tc full) (initP A.tapes) [])

/-- **Parsing a rejected verifier-finish word** `w` (`finZ w = none`) on the buffer: the buffer is
erased and the simulation resumes. -/
def ParseRej : Prop :=
  ∀ (cx : Ctx A) {y : List Bool} (ip : Fin (y.length + 2)) (F : Fin (nT A.tapes) → ℤ → Option Bool)
    (P : Fin (nT A.tapes) → ℤ) (out w : List Bool), finZ w = none →
    F (tBuf A.tapes) = tapeOfList w → P (tBuf A.tapes) = w.length →
    ∃ n, n ≤ 4 * w.length + 7 ∧
      DetPath (simN A ℓ Tc full) stopN n (ncfg (some (sPh 8 none cx)) ip F P out)
        (ncfg (some (sSim cx.1 cx.2.1 cx.2.2 none)) ip
          (Function.update F (tBuf A.tapes) fun _ => none) (Function.update P (tBuf A.tapes) 0) out)

/-- **Parsing an accepted verifier-finish word** `false :: frame z` on the buffer, with the
challenge `cl` on `chl` (head at its end): `frame cl ++ frame z` is written and the machine
halts. -/
def ParseAcc : Prop :=
  ∀ (cx : Ctx A) {y : List Bool} (ip : Fin (y.length + 2)) (F : Fin (nT A.tapes) → ℤ → Option Bool)
    (P : Fin (nT A.tapes) → ℤ) (z cl : List Bool),
    F (tBuf A.tapes) = tapeOfList (false :: MultiTapeTM.frame z) →
    P (tBuf A.tapes) = (false :: MultiTapeTM.frame z).length →
    F (tChl A.tapes) = tapeOfList cl → P (tChl A.tapes) = cl.length →
    ∃ (n : ℕ) (c' : Config (nT A.tapes) Bool (NS A ℓ Tc) Empty y),
      n ≤ 4 * (false :: MultiTapeTM.frame z).length + 3 * cl.length + 12 ∧
      DetPath (simN A ℓ Tc full) stopN n (ncfg (some (sPh 8 none cx)) ip F P []) c' ∧
      c'.tapes.state = none ∧ c'.tapes.output = encodeTuple [cl, z]

end SimN
end SchnorrID
end Foundations
