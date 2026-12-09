import Definitions.Def_Foundations_SchnorrID_SimNInv
import Definitions.Def_Foundations_SchnorrID_SimNParse

/-!
# Schnorr identification: the simulation before and after the attempt, step by step

Support for `Foundations.SchnorrID.machSim_exists` (Boneh–Shoup v0.6, proof of Theorem 19.1).
The invariants `EmbPre` (before the attempt: `A`'s configuration embedded in the closed simulator
`SimN.simN` with the flag in the control, every answer `[]`, the clock `t` at least `potPre`) and
`EmbPost c` (after the attempt with challenge `c`: the challenge on `chl`, the attempt answer on
`ans` while live, `t` at least `potPost`), and their preservation by one step of `A`:

* `pre_step`, `pre_query`, `pre_attempt` (before the attempt; with a stored coin `ob` for `A`'s
  first step);
* `post_step`, `post_query`, `post_finish` (after the attempt).
-/

namespace Foundations
namespace SchnorrID
namespace SimN

open SigabaNeo Cslib Turing MultiTapeMachine StopSim

variable {A : Machine 3} {ℓ Tc : ℕ} {full : Bool} {x y : List Bool}

/-- The clock needed before the attempt (`f` steps of `A` left, a buffer of `n` bits). -/
def potPre (ℓ f n : ℕ) : ℕ := 8 * f + 4 * n + 9 * ℓ + 40

/-- The clock needed after the attempt. -/
def potPost (ℓ f n : ℕ) : ℕ := 8 * f + 4 * n + 3 * ℓ + 20

variable (A ℓ Tc full x y) in
/-- **The invariant before the attempt** (with a stored coin `ob`). -/
def EmbPreO (ob : Option Bool) (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (f : ℕ)
    (imp : Bool) (cN : Config (nT A.tapes) Bool (NS A ℓ Tc) Empty y) (t : ℕ) : Prop :=
  ∃ q sd ipN, cA.tapes.state = some q ∧ MirOK A x (mirL y Tc full) cA.tapes.inputPos sd ∧
    cA.tapes.inputPos.val + f ≤ A.time + 1 ∧ AnsOK cA false (fun _ => none) 0 ∧
    cN = emb cA (some (sSim q sd (false, imp) ob)) ipN (mirL y Tc full) (fun _ => none) 0
      (fun _ => none) 0 ∧
    potPre ℓ f (cA.channels 2).queryBuffer.length ≤ t

variable (A ℓ Tc full x y) in
/-- **The invariant after the attempt** with challenge `c`. -/
def EmbPost (c : Chal ℓ) (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (f : ℕ)
    (cN : Config (nT A.tapes) Bool (NS A ℓ Tc) Empty y) (t : ℕ) : Prop :=
  ∃ q sd ipN live Fa pa, cA.tapes.state = some q ∧
    MirOK A x (mirL y Tc full) cA.tapes.inputPos sd ∧
    cA.tapes.inputPos.val + f ≤ A.time + 1 ∧ AnsOK cA live Fa pa ∧
    cN = emb cA (some (sSim q sd (true, live) none)) ipN (mirL y Tc full)
      (tapeOfList (List.ofFn c)) ℓ Fa pa ∧
    potPost ℓ f (cA.channels 2).queryBuffer.length ≤ t

/-! ### Answers after a step and after a query -/

theorem ansOK_step (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (live : Bool)
    (Fa : ℤ → Option Bool) (pa : ℤ) (h : AnsOK cA live Fa pa)
    (a : Turing.Action A.tapes Bool (Fin A.states)) (sy : Fin 3 → Option Bool)
    (mv : Fin 3 → SignType) :
    AnsOK (cA.step a sy mv) live Fa (pa + if live then (mv 1 : ℤ) else 0) := by
  obtain ⟨h0, h2, h1⟩ := h
  refine ⟨h0, h2, ?_⟩
  cases live
  · exact h1
  · obtain ⟨hF, hp⟩ := h1
    exact ⟨hF, by simp [Config.step, hp]⟩

theorem ansOK_receive (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (live : Bool)
    (Fa : ℤ → Option Bool) (pa : ℤ) (h : AnsOK cA live Fa pa) (o : Fin 3) (nx : Fin A.states) :
    AnsOK (cA.receive o nx []) (live && decide (o ≠ 1)) Fa pa := by
  obtain ⟨h0, h2, h1⟩ := h
  rcases (show o = 0 ∨ o = 1 ∨ o = 2 by omega) with rfl | rfl | rfl
  · refine ⟨by simp [Config.receive], by simp [Config.receive, h2], ?_⟩
    cases live
    · simpa [Config.receive] using h1
    · simpa [Config.receive] using h1
  · refine ⟨by simp [Config.receive, h0], by simp [Config.receive, h2], ?_⟩
    simp [Config.receive]
  · refine ⟨by simp [Config.receive, h0], by simp [Config.receive], ?_⟩
    cases live
    · simpa [Config.receive] using h1
    · simpa [Config.receive] using h1

theorem state_receive (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (o : Fin 3)
    (nx : Fin A.states) (r : List Bool) : (cA.receive o nx r).tapes.state = some nx := rfl

theorem inputPos_receive (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (o : Fin 3)
    (nx : Fin A.states) (r : List Bool) :
    (cA.receive o nx r).tapes.inputPos = cA.tapes.inputPos := rfl

theorem buf_receive (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (o : Fin 3)
    (nx : Fin A.states) (r : List Bool) (ho : o ≠ 2) :
    ((cA.receive o nx r).channels 2).queryBuffer = (cA.channels 2).queryBuffer := by
  simp [Config.receive, Function.update_of_ne (Ne.symm ho)]

theorem buf_receive2 (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x)
    (nx : Fin A.states) (r : List Bool) :
    ((cA.receive 2 nx r).channels 2).queryBuffer = [] := by
  simp [Config.receive]

theorem buf_step (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x)
    (a : Turing.Action A.tapes Bool (Fin A.states)) (sy : Fin 3 → Option Bool)
    (mv : Fin 3 → SignType) :
    ((cA.step a sy mv).channels 2).queryBuffer.length ≤
      (cA.channels 2).queryBuffer.length + 1 := by
  simp only [Config.step, List.length_append]
  rcases sy 2 <;> simp

/-! ### An ordinary step -/

/-- **An ordinary step before the attempt.** -/
theorem pre_step (ob : Option Bool) (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (f : ℕ)
    (imp : Bool) (cN : Config (nT A.tapes) Bool (NS A ℓ Tc) Empty y) (t : ℕ)
    (h : EmbPreO A ℓ Tc full x y ob cA (f + 1) imp cN t) (q : Fin A.states)
    (hq : cA.tapes.state = some q) (b' : Bool) (c' : Config A.tapes Bool (Fin A.states) (Fin 3) x)
    (hs : stepO A.machine cA q (ob.getD b') = .inl c') :
    1 ≤ t ∧ (c'.tapes.state = none ∨
      EmbPreO A ℓ Tc full x y none c' f imp (stepB (simN A ℓ Tc full) b' cN) (t - 1)) := by
  obtain ⟨q0, sd, ipN, hq0, hmir, hip, hans, rfl, hpot⟩ := h
  rw [hq] at hq0; cases hq0
  obtain ⟨a, sy, mv, htr, rfl⟩ := stepO_inl cA q _ c' hs
  refine ⟨by unfold potPre at hpot; omega, ?_⟩
  rw [sim_step full cA q hq _ sd (false, imp) ob ipN _ _ _ _ hmir hans b' a sy mv htr]
  rcases hst : a.state with _ | q'
  · left; show (a.apply cA.tapes).state = none; simp [Turing.Action.apply, hst]
  · right
    obtain ⟨hmir', hip'⟩ := mirOK_step _ _ sd f hmir hip a.inputTape
    refine ⟨q', newSd a.inputTape sd, ipN, by simp [Config.step, Turing.Action.apply, hst],
      hmir', hip', ?_, ?_, ?_⟩
    · have := ansOK_step cA false _ 0 hans a sy mv
      simpa using this
    · simp [emb]
    · have := buf_step cA a sy mv
      unfold potPre at hpot ⊢; omega

/-- **An ordinary step after the attempt.** -/
theorem post_step (c : Chal ℓ) (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (f : ℕ)
    (cN : Config (nT A.tapes) Bool (NS A ℓ Tc) Empty y) (t : ℕ)
    (h : EmbPost A ℓ Tc full x y c cA (f + 1) cN t) (q : Fin A.states)
    (hq : cA.tapes.state = some q) (b : Bool) (c' : Config A.tapes Bool (Fin A.states) (Fin 3) x)
    (hs : stepO A.machine cA q b = .inl c') :
    1 ≤ t ∧ (c'.tapes.state = none ∨
      EmbPost A ℓ Tc full x y c c' f (stepB (simN A ℓ Tc full) b cN) (t - 1)) := by
  obtain ⟨q0, sd, ipN, live, Fa, pa, hq0, hmir, hip, hans, rfl, hpot⟩ := h
  rw [hq] at hq0; cases hq0
  obtain ⟨a, sy, mv, htr, rfl⟩ := stepO_inl cA q _ c' hs
  refine ⟨by unfold potPost at hpot; omega, ?_⟩
  rw [sim_step full cA q hq _ sd (true, live) none ipN _ _ _ _ hmir hans b a sy mv htr]
  rcases hst : a.state with _ | q'
  · left; show (a.apply cA.tapes).state = none; simp [Turing.Action.apply, hst]
  · right
    obtain ⟨hmir', hip'⟩ := mirOK_step _ _ sd f hmir hip a.inputTape
    refine ⟨q', newSd a.inputTape sd, ipN, live, Fa, _, by
      simp [Config.step, Turing.Action.apply, hst], hmir', hip',
      ansOK_step cA live Fa pa hans a sy mv, by simp [emb], ?_⟩
    have := buf_step cA a sy mv
    unfold potPost at hpot ⊢; omega

end SimN
end SchnorrID
end Foundations
