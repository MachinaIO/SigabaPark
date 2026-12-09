import Definitions.Def_Foundations_StopSim
import SigabaNeoStd.Machines.Compose.Plumbing

/-!
# Single steps and coin-independent paths of closed machines, in a tape layout

Generic support for building closed simulators with the step conditions of
`Def_Foundations_StopSim` (`StopSim.DetPath`, `StopSim.Reach`, `StopSim.ReachC`), used for
Schnorr identification (Boneh–Shoup v0.6, proof of Theorem 19.1). Nothing here is specific to a
primitive.

* `ncfg q ip F P out`: a configuration of a closed machine given by its state, input head, work
  tapes `F`, heads `P` and output; `stepB_ncfg`: one step of an instruction `insS m W o q'`
  (input move, work-tape action, output, successor) in this layout;
* `onT j s d`: the work-tape action on tape `j` only, with `ncfg_onT`;
* `detPath_chain` (a chain of coin-independent steps is a `DetPath`), `detPath_trans`,
  `detPath_succ`;
* the loops on one tape holding a word `l` at `0, …, |l| - 1`: `rewind_runs` (step left, then
  leftwards to the blank, then one step right: the head back at `0`) and `erase_runs` (the same,
  erasing).
-/

namespace Foundations
namespace StopSim

open SigabaNeo Cslib Turing MultiTapeMachine Compose

variable {k : ℕ} {S : Type} {y : List Bool}

/-- A configuration of a closed machine, given by its components. -/
def ncfg (q : Option S) (ip : Fin (y.length + 2)) (F : Fin k → ℤ → Option Bool) (P : Fin k → ℤ)
    (out : List Bool) : Config k Bool S Empty y :=
  ⟨⟨q, ip, F, P, out⟩, fun e => e.elim⟩

@[simp] theorem ncfg_state (q : Option S) (ip : Fin (y.length + 2)) (F : Fin k → ℤ → Option Bool)
    (P : Fin k → ℤ) (out : List Bool) : (ncfg q ip F P out).tapes.state = q := rfl

@[simp] theorem ncfg_output (q : Option S) (ip : Fin (y.length + 2)) (F : Fin k → ℤ → Option Bool)
    (P : Fin k → ℤ) (out : List Bool) : (ncfg q ip F P out).tapes.output = out := rfl

theorem ncfg_eta (c : Config k Bool S Empty y) :
    c = ncfg c.tapes.state c.tapes.inputPos c.tapes.workTapes c.tapes.workTapePos c.tapes.output :=
  Config.ext rfl (funext fun e => e.elim)

/-- An instruction of a closed machine. -/
def insS (m : SignType) (W : Fin k → Option (Option Bool) × SignType) (o : Option Bool)
    (q : Option S) : MultiTapeMachine.Action k Bool S Empty :=
  .step ⟨m, W, o, q⟩ (fun e => e.elim) (fun e => e.elim)

/-- **One step** in the layout. -/
theorem stepB_ncfg (N : MultiTapePTM k Bool S) (b : Bool) (s : S) (ip : Fin (y.length + 2))
    (F : Fin k → ℤ → Option Bool) (P : Fin k → ℤ) (out : List Bool) (m : SignType)
    (W : Fin k → Option (Option Bool) × SignType) (o : Option Bool) (q' : Option S)
    (h : N.tr s ((ncfg (some s) ip F P out).tapes.inputSymbol) (fun i => F i (P i))
      (fun e => e.elim) b = insS m W o q') :
    stepB N b (ncfg (some s) ip F P out) =
      ncfg q' (moveInputPos ip m) (fun i => Compose.upd (F i) (P i) (W i).1)
        (fun i => P i + (W i).2) (out ++ o.toList) := by
  have ha : (ncfg (some s) ip F P out).answerSymbols = fun e => e.elim := funext fun e => e.elim
  have hw : (ncfg (some s) ip F P out).tapes.workTapeSymbols = fun i => F i (P i) := rfl
  simp only [stepB, MultiTapeMachine.step, MultiTapePTM.withCoin, ncfg_state, ha, hw, h, insS]
  refine Config.ext ?_ (funext fun e => e.elim)
  refine Cfg.ext rfl rfl (funext fun i => ?_) rfl rfl
  simp only [Config.step, Turing.Action.apply, ncfg]
  rcases (W i).1 with _ | x <;> rfl

/-- The work-tape action on tape `j` only. -/
def onT (j : Fin k) (s : Option (Option Bool)) (d : SignType) :
    Fin k → Option (Option Bool) × SignType := fun i => if i = j then (s, d) else (none, 0)

theorem onT_F (F : Fin k → ℤ → Option Bool) (P : Fin k → ℤ) (j : Fin k) (s : Option (Option Bool))
    (d : SignType) :
    (fun i => Compose.upd (F i) (P i) (onT j s d i).1) =
      Function.update F j (Compose.upd (F j) (P j) s) := by
  funext i
  by_cases h : i = j
  · subst h; simp [onT]
  · simp [onT, h, Compose.upd]

theorem onT_P (P : Fin k → ℤ) (j : Fin k) (s : Option (Option Bool)) (d : SignType) :
    (fun i => P i + (onT j s d i).2) = Function.update P j (P j + d) := by
  funext i
  by_cases h : i = j
  · subst h; simp [onT]
  · simp [onT, h]

/-! ### Coin-independent paths -/

section Paths

variable (N : MultiTapePTM k Bool S)

theorem detPath_succ (stop : S → Bool) (n : ℕ) (c c₁ c' : Config k Bool S Empty y) (q : S)
    (hq : c.tapes.state = some q) (hs : stop q = false) (h1 : ∀ b, stepB N b c = c₁)
    (h : DetPath N stop n c₁ c') : DetPath N stop (n + 1) c c' :=
  ⟨⟨q, hq, hs⟩, by rw [h1, h1], by rw [h1]; exact h⟩

theorem detPath_trans (stop : S → Bool) :
    ∀ (a b : ℕ) (c c₁ c' : Config k Bool S Empty y), DetPath N stop a c c₁ →
      DetPath N stop b c₁ c' → DetPath N stop (a + b) c c' := by
  intro a
  induction a with
  | zero => intro b c c₁ c' h1 h2; rw [DetPath] at h1; subst h1; simpa using h2
  | succ a ih =>
    intro b c c₁ c' ⟨hl, hd, hp⟩ h2
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact ⟨hl, hd, ih b _ c₁ c' hp h2⟩

/-- **A chain of coin-independent steps** is a `DetPath`. -/
theorem detPath_chain (stop : S → Bool) (G : ℕ → Config k Bool S Empty y) :
    ∀ n, (∀ j, j < n → (∃ q, (G j).tapes.state = some q ∧ stop q = false) ∧
      ∀ b, stepB N b (G j) = G (j + 1)) → DetPath N stop n (G 0) (G n) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have h' := ih fun j hj => h j (by omega)
    have hl := h n (by omega)
    have ht := detPath_trans N stop n 1 (G 0) (G n) (G (n + 1)) h' ?_
    · exact ht
    · obtain ⟨⟨q, hq, hs⟩, hb⟩ := hl
      exact detPath_succ N stop 0 _ _ _ q hq hs hb rfl

end Paths

/-! ### Loops on one tape -/

section Loops

variable (N : MultiTapePTM k Bool S) (stop : S → Bool) (X : Fin k) (s0 s1 nxt : S)

/-- **Rewinding** a tape that holds `l`: from the head at `h ≤ |l|`, `h + 2` steps (one step
left, then leftwards up to the blank, then one step right) bring the head to `0`. -/
theorem rewind_runs (hs0 : stop s0 = false) (hs1 : stop s1 = false)
    (h0 : ∀ x w b, N.tr s0 x w (fun e => e.elim) b = insS 0 (onT X none (-1)) none (some s1))
    (h1 : ∀ x w b, N.tr s1 x w (fun e => e.elim) b =
      if w X = none then insS 0 (onT X none 1) none (some nxt)
      else insS 0 (onT X none (-1)) none (some s1))
    (ip : Fin (y.length + 2)) (F : Fin k → ℤ → Option Bool) (P : Fin k → ℤ) (out : List Bool)
    (l : List Bool) (hF : F X = tapeOfList l) (h : ℕ) (hh : h ≤ l.length) (hP : P X = h) :
    DetPath N stop (h + 2) (ncfg (some s0) ip F P out)
      (ncfg (some nxt) ip F (Function.update P X 0) out) := by
  have hmv : ∀ (z : ℤ), moveInputPos ip 0 = ip := fun _ => moveInputPos_zero ip
  -- the loop: from the head at `p - 1` (`p ≤ h`) in state `s1`
  have loop : ∀ p : ℕ, p ≤ l.length →
      DetPath N stop (p + 1) (ncfg (some s1) ip F (Function.update P X ((p : ℤ) - 1)) out)
        (ncfg (some nxt) ip F (Function.update P X 0) out) := by
    intro p
    induction p with
    | zero =>
      intro _
      refine detPath_succ N stop 0 _ _ _ s1 rfl hs1 (fun b => ?_) rfl
      rw [stepB_ncfg N b s1 ip F _ out 0 (onT X none 1) none (some nxt), onT_F, onT_P]
      · simp [Compose.upd, moveInputPos_zero]
      · have hm : tapeOfList l (-1) = none := (tapeOfList_eq_none_iff _ _).2 (Or.inl (by norm_num))
        rw [h1]; simp [hF, hm]
    | succ p ih =>
      intro hp
      refine detPath_succ N stop _ _ _ _ s1 rfl hs1 (fun b => ?_) (ih (by omega))
      rw [stepB_ncfg N b s1 ip F _ out 0 (onT X none (-1)) none (some s1), onT_F, onT_P]
      · simp only [Compose.upd, Function.update_self, moveInputPos_zero, List.append_nil,
          Function.update_idem, Option.toList_none]
        congr 2
        all_goals first
          | exact Function.update_eq_self _ _
          | (rw [show ((-1 : SignType) : ℤ) = -1 from rfl]; push_cast; ring)
      · rw [h1]
        have hne : tapeOfList l ((p : ℤ) + 1 - 1) ≠ none := by
          rw [show ((p : ℤ) + 1 - 1) = (p : ℤ) by ring, Ne, tapeOfList_eq_none_iff]; omega
        simp only [Function.update_self, hF, Nat.cast_add, Nat.cast_one]
        rw [if_neg hne]
  refine detPath_succ N stop (h + 1) _ _ _ s0 rfl hs0 (fun b => ?_) (loop h hh)
  rw [stepB_ncfg N b s0 ip F P out 0 (onT X none (-1)) none (some s1) (h0 _ _ _), onT_F, onT_P]
  simp only [Compose.upd, moveInputPos_zero, List.append_nil, Option.toList_none, hP]
  congr 1
  · funext i; by_cases hi : i = X
    · subst hi; simp [hF]
    · simp [hi]

/-- **Erasing** a tape that holds `l`, from the head at its end: `|l| + 2` steps leave it blank
with the head at `0`. -/
theorem erase_runs (hs0 : stop s0 = false) (hs1 : stop s1 = false)
    (h0 : ∀ x w b, N.tr s0 x w (fun e => e.elim) b = insS 0 (onT X none (-1)) none (some s1))
    (h1 : ∀ x w b, N.tr s1 x w (fun e => e.elim) b =
      if w X = none then insS 0 (onT X none 1) none (some nxt)
      else insS 0 (onT X (some none) (-1)) none (some s1))
    (ip : Fin (y.length + 2)) (F : Fin k → ℤ → Option Bool) (P : Fin k → ℤ) (out : List Bool)
    (l : List Bool) (hF : F X = tapeOfList l) (hP : P X = l.length) :
    DetPath N stop (l.length + 2) (ncfg (some s0) ip F P out)
      (ncfg (some nxt) ip (Function.update F X fun _ => none) (Function.update P X 0) out) := by
  -- the loop: cells `0, …, p - 1` still hold `l`, the rest is blank, the head at `p - 1`
  have loop : ∀ p : ℕ, p ≤ l.length →
      DetPath N stop (p + 1) (ncfg (some s1) ip (Function.update F X (tapeOfList (l.take p)))
          (Function.update P X ((p : ℤ) - 1)) out)
        (ncfg (some nxt) ip (Function.update F X fun _ => none) (Function.update P X 0) out) := by
    intro p
    induction p with
    | zero =>
      intro _
      refine detPath_succ N stop 0 _ _ _ s1 rfl hs1 (fun b => ?_) rfl
      rw [stepB_ncfg N b s1 ip _ _ out 0 (onT X none 1) none (some nxt), onT_F, onT_P]
      · simp [Compose.upd, moveInputPos_zero]
      · rw [h1]; simp
    | succ p ih =>
      intro hp
      refine detPath_succ N stop _ _ _ _ s1 rfl hs1 (fun b => ?_) (ih (by omega))
      rw [stepB_ncfg N b s1 ip _ _ out 0 (onT X (some none) (-1)) none (some s1), onT_F, onT_P]
      · simp only [Compose.upd, Function.update_self, moveInputPos_zero, List.append_nil,
          Function.update_idem, Option.toList_none]
        congr 2
        · rw [show (((p + 1 : ℕ) : ℤ) - 1) = ((p : ℕ) : ℤ) by push_cast; ring]
          funext z
          rcases z with z | z
          · by_cases hz : z = p
            · subst hz; simp
            · rw [Function.update_of_ne (by simpa using hz)]
              show (List.take (p + 1) l)[z]? = (List.take p l)[z]?
              rw [List.getElem?_take, List.getElem?_take]
              by_cases hzp : z < p
              · rw [if_pos hzp, if_pos (by omega)]
              · rw [if_neg hzp, if_neg (by omega)]
          · simp
        · rw [show ((-1 : SignType) : ℤ) = -1 from rfl]; push_cast; ring
      · rw [h1]
        have hne : tapeOfList (l.take (p + 1)) ((p : ℤ) + 1 - 1) ≠ none := by
          rw [show ((p : ℤ) + 1 - 1) = ((p : ℕ) : ℤ) by ring, Ne, tapeOfList_eq_none_iff]
          simp only [List.length_take]; omega
        simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
        rw [if_neg hne]
  have hl := loop l.length le_rfl
  rw [List.take_length, ← hF, Function.update_eq_self] at hl
  refine detPath_succ N stop (l.length + 1) _ _ _ s0 rfl hs0 (fun b => ?_) hl
  rw [stepB_ncfg N b s0 ip F P out 0 (onT X none (-1)) none (some s1) (h0 _ _ _), onT_F, onT_P]
  simp only [Compose.upd, moveInputPos_zero, List.append_nil, Option.toList_none, hP,
    Function.update_eq_self]
  rw [show ((-1 : SignType) : ℤ) = -1 from rfl, ← sub_eq_add_neg]

end Loops

end StopSim
end Foundations
