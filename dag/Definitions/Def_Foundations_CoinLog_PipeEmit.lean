import Definitions.Def_Foundations_CoinLog_PipeErase
import SigabaNeoStd.Machines.Prog.FrameIO

/-!
# Pipeline kit: emitting the pair of outputs

The machine `jTM k` acts on `k + 5` tapes and only moves the heads of tapes `k + 3` and `k + 4`
(the output buffers of the two passes) and writes the real output. For each buffer in turn
(states `0`–`3`, then `4`–`7`) it rewinds the buffer (head from the end of the word to cell `0`)
and emits its frame (`true b` per bit `b`, then `false`). `runs_jTM`: from buffers
`tapeOfList o₁`, `tapeOfList o₂` with their heads at their ends and the output `[]`, it halts
after at most `3 |o₁| + 3 |o₂| + 6` steps with the output `encodeTuple [o₁, o₂]`, all tapes and
heads as at the start.
-/

namespace Foundations
namespace Pipe

open SigabaNeo SigabaNeo.Compose Cslib Turing MultiTapeMachine

variable {k : ℕ} {x : List Bool}

/-- The buffer of pass `w` (`false`: pass 1, tape `k + 3`; `true`: pass 2, tape `k + 4`). -/
def idx (k : ℕ) (w : Bool) : Fin (k + 5) := if w then ⟨k + 4, by omega⟩ else ⟨k + 3, by omega⟩

/-- A configuration of the emission: the head of buffer `w` at `p`, the other heads `P0`. -/
def jc {S : Type} (F0 : Fin (k + 5) → ℤ → Option Bool) (P0 : Fin (k + 5) → ℤ) (w : Bool)
    (q : Option S) (ip : Fin (x.length + 2)) (p : ℤ) (out : List Bool) :
    Config (k + 5) Bool S (Fin 0) x :=
  bc q ip F0 (fun i => if i = idx k w then p else P0 i) out

theorem jc_self {S : Type} (F0 : Fin (k + 5) → ℤ → Option Bool) (P0 : Fin (k + 5) → ℤ) (w : Bool)
    (q : Option S) (ip : Fin (x.length + 2)) (out : List Bool) :
    jc F0 P0 w q ip (P0 (idx k w)) out = bc q ip F0 P0 out := by
  unfold jc; congr 1; funext i; split_ifs with h <;> simp [h]

/-- An action of the emission: move buffer `w` by `d`, emit `o`. -/
def jAct {S : Type} (w : Bool) (d : SignType) (o : Option Bool) (q : Option S) :
    Turing.Action (k + 5) Bool S :=
  ⟨0, fun i => if i = idx k w then (none, d) else (none, 0), o, q⟩

theorem jc_step {S : Type} (F0 : Fin (k + 5) → ℤ → Option Bool) (P0 : Fin (k + 5) → ℤ) (w : Bool)
    (q q' : Option S) (ip : Fin (x.length + 2)) (p : ℤ) (out : List Bool) (d : SignType)
    (o : Option Bool) (sym : Fin 0 → Option Bool) (mv : Fin 0 → SignType) :
    (jc F0 P0 w q ip p out).step (jAct w d o q') sym mv =
      jc F0 P0 w q' ip (p + d) (out ++ o.toList) := by
  unfold jc jAct
  rw [bc_step]
  congr 1
  all_goals first | (simp; done) | (funext i; split_ifs <;> rfl) | (funext i; split_ifs <;> simp)

/-- The transition of the emission, reading the two buffers. -/
def jStep (k : ℕ) (q : Fin 8) (s1 s2 : Option Bool) : Turing.Action (k + 5) Bool (Fin 8) :=
  if q.val = 0 then jAct false (-1) none (some 1)
  else if q.val = 1 then
    (if s1 = none then jAct false 1 none (some 2) else jAct false (-1) none (some 1))
  else if q.val = 2 then
    (if s1 = none then jAct false 0 (some false) (some 4) else jAct false 0 (some true) (some 3))
  else if q.val = 3 then jAct false 1 (some (s1.getD false)) (some 2)
  else if q.val = 4 then jAct true (-1) none (some 5)
  else if q.val = 5 then
    (if s2 = none then jAct true 1 none (some 6) else jAct true (-1) none (some 5))
  else if q.val = 6 then
    (if s2 = none then jAct true 0 (some false) none else jAct true 0 (some true) (some 7))
  else jAct true 1 (some (s2.getD false)) (some 6)

/-- **The emission machine.** -/
def jTM (k : ℕ) : MultiTapePTM (k + 5) Bool (Fin 8) (Fin 0) where
  initial := 0
  tr q _ w _ := fun _ => .step (jStep k q (w (idx k false)) (w (idx k true))) Fin.elim0 Fin.elim0

/-- The first state of the block of buffer `w`. -/
def q0 (w : Bool) : ℕ := if w then 4 else 0

/-- The state after the block of buffer `w`. -/
def qEnd (w : Bool) : Option (Fin 8) := if w then none else some 4

/-- The symbol of buffer `w`. -/
def sel (w : Bool) (s1 s2 : Option Bool) : Option Bool := if w then s2 else s1

theorem jStep0 (w : Bool) (s1 s2 : Option Bool) :
    jStep k ⟨q0 w, by cases w <;> simp [q0]⟩ s1 s2 = jAct w (-1) none (some ⟨q0 w + 1, by
      cases w <;> simp [q0]⟩) := by
  cases w <;> simp [jStep, q0]

theorem jStep1n (w : Bool) (s1 s2 : Option Bool) (h : sel w s1 s2 = none) :
    jStep k ⟨q0 w + 1, by cases w <;> simp [q0]⟩ s1 s2 = jAct w 1 none (some ⟨q0 w + 2, by
      cases w <;> simp [q0]⟩) := by
  cases w <;> simp [sel] at h <;> simp [jStep, q0, h]

theorem jStep1s (w : Bool) (s1 s2 : Option Bool) (b : Bool) (h : sel w s1 s2 = some b) :
    jStep k ⟨q0 w + 1, by cases w <;> simp [q0]⟩ s1 s2 = jAct w (-1) none (some ⟨q0 w + 1, by
      cases w <;> simp [q0]⟩) := by
  cases w <;> simp [sel] at h <;> simp [jStep, q0, h]

theorem jStep2n (w : Bool) (s1 s2 : Option Bool) (h : sel w s1 s2 = none) :
    jStep k ⟨q0 w + 2, by cases w <;> simp [q0]⟩ s1 s2 = jAct w 0 (some false) (qEnd w) := by
  cases w <;> simp [sel] at h <;> simp [jStep, q0, h, qEnd]

theorem jStep2s (w : Bool) (s1 s2 : Option Bool) (b : Bool) (h : sel w s1 s2 = some b) :
    jStep k ⟨q0 w + 2, by cases w <;> simp [q0]⟩ s1 s2 = jAct w 0 (some true) (some ⟨q0 w + 3, by
      cases w <;> simp [q0]⟩) := by
  cases w <;> simp [sel] at h <;> simp [jStep, q0, h]

theorem jStep3 (w : Bool) (s1 s2 : Option Bool) (b : Bool) (h : sel w s1 s2 = some b) :
    jStep k ⟨q0 w + 3, by cases w <;> simp [q0]⟩ s1 s2 = jAct w 1 (some b) (some ⟨q0 w + 2, by
      cases w <;> simp [q0]⟩) := by
  cases w <;> simp [sel] at h <;> simp [jStep, q0, h]

section Runs

variable (F0 : Fin (k + 5) → ℤ → Option Bool) (P0 : Fin (k + 5) → ℤ) (w : Bool)
  (ip : Fin (x.length + 2))

theorem jc_sel (q : Option (Fin 8)) (p : ℤ) (out : List Bool) :
    sel w ((jc F0 P0 w q ip p out).tapes.workTapeSymbols (idx k false))
      ((jc F0 P0 w q ip p out).tapes.workTapeSymbols (idx k true)) = F0 (idx k w) p := by
  cases w <;> simp [sel, jc, bc, Cfg.workTapeSymbols]

/-- One live step of the emission. -/
theorem j_cons {q : Fin 8} {p : ℤ} {out : List Bool} {d : SignType} {o : Option Bool}
    {q' : Option (Fin 8)} {t : ℕ} {f : Config (k + 5) Bool (Fin 8) (Fin 0) x}
    (hact : ∀ s1 s2, sel w s1 s2 = F0 (idx k w) p → jStep k q s1 s2 = jAct w d o q')
    (h : Runs (jTM k) (jc F0 P0 w q' ip (p + d) (out ++ o.toList)) t f) :
    Runs (jTM k) (jc F0 P0 w (some q) ip p out) (t + 1) f := by
  refine runs_cons (by simp [jc]) ?_ h
  refine (law_one_det _ _ rfl (jAct w d o q') Fin.elim0 Fin.elim0 (fun _ => ?_)).trans
    (by rw [jc_step])
  show Action.step (jStep k q _ _) Fin.elim0 Fin.elim0 = _
  rw [hact _ _ (jc_sel F0 P0 w ip (some q) p out)]

/-- The halting step of the emission. -/
theorem j_halt {q : Fin 8} {p : ℤ} {out : List Bool} {d : SignType} {o : Option Bool}
    (hact : ∀ s1 s2, sel w s1 s2 = F0 (idx k w) p → jStep k q s1 s2 = jAct w d o none) :
    Runs (jTM k) (jc F0 P0 w (some q) ip p out) 1 (jc F0 P0 w none ip (p + d) (out ++ o.toList)) := by
  refine runs_halt (by simp [jc]) ?_ (by simp [jc])
  refine (law_one_det _ _ rfl (jAct w d o none) Fin.elim0 Fin.elim0 (fun _ => ?_)).trans
    (by rw [jc_step])
  show Action.step (jStep k q _ _) Fin.elim0 Fin.elim0 = _
  rw [hact _ _ (jc_sel F0 P0 w ip (some q) p out)]

/-- **The block of buffer `w`**: rewind, then emit the frame. -/
theorem runs_block (o : List Bool) (hF : F0 (idx k w) = tapeOfList o) (out : List Bool) :
    ∃ t, t ≤ 3 * o.length + 3 ∧
      ∀ {t' : ℕ} {f : Config (k + 5) Bool (Fin 8) (Fin 0) x}
        (_ : (qEnd w).isSome → Runs (jTM k) (jc F0 P0 w (qEnd w) ip o.length
          (out ++ MultiTapeTM.frame o)) t' f)
        (_ : (qEnd w).isNone → f = jc F0 P0 w (qEnd w) ip o.length (out ++ MultiTapeTM.frame o) ∧
          t' = 0),
        Runs (jTM k) (jc F0 P0 w (some ⟨q0 w, by cases w <;> simp [q0]⟩) ip o.length out)
          (t' + t) f := by
  refine ⟨o.length + 2 + (2 * o.length + 1), by omega, fun {t' f} hS hN => ?_⟩
  -- emission from position j
  have emit : ∀ m j (out' : List Bool), j + m = o.length →
      out' ++ MultiTapeTM.frame (o.drop j) = out ++ MultiTapeTM.frame o →
      Runs (jTM k) (jc F0 P0 w (some ⟨q0 w + 2, by cases w <;> simp [q0]⟩) ip j out')
        (t' + (2 * m + 1)) f := by
    intro m
    induction m with
    | zero =>
      intro j out' hj hout
      obtain rfl : j = o.length := by omega
      rw [List.drop_length, Tape.Prog.frame_nil] at hout
      have hs : F0 (idx k w) (o.length : ℤ) = none := by
        rw [hF, tapeOfList_ofNat]; simp
      cases w with
      | true =>
        obtain ⟨rfl, rfl⟩ := hN rfl
        have := j_halt F0 P0 true ip (q := ⟨q0 true + 2, by simp [q0]⟩) (p := o.length)
          (out := out') (fun s1 s2 h => jStep2n true s1 s2 (h.trans hs))
        simpa [hout, qEnd] using this
      | false =>
        have hr := hS rfl
        refine j_cons F0 P0 false ip (fun s1 s2 h => jStep2n false s1 s2 (h.trans hs)) ?_
        simpa [hout] using hr
    | succ m ih =>
      intro j out' hj hout
      have hjl : j < o.length := by omega
      have hs : F0 (idx k w) (j : ℤ) = some o[j] := by
        rw [hF, tapeOfList_ofNat]; simp [List.getElem?_eq_getElem hjl]
      have hdrop : o.drop j = o[j] :: o.drop (j + 1) := List.drop_eq_getElem_cons hjl
      rw [hdrop, Tape.Prog.frame_cons] at hout
      have h2 := ih (j + 1) (out' ++ [true, o[j]]) (by omega) (by simpa using hout)
      have h3 := j_cons F0 P0 w ip (q := ⟨q0 w + 3, by cases w <;> simp [q0]⟩) (p := j)
        (out := out' ++ [true]) (d := 1) (o := some o[j])
        (q' := some ⟨q0 w + 2, by cases w <;> simp [q0]⟩)
        (fun s1 s2 h => jStep3 (k := k) w s1 s2 _ (h.trans hs))
        (by convert h2 using 2; all_goals first | rfl | (simp; done) | (push_cast; ring1) | (simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | (simp; ring1) | omega)
      have h4 := j_cons F0 P0 w ip (q := ⟨q0 w + 2, by cases w <;> simp [q0]⟩) (p := j)
        (out := out') (d := 0) (o := some true) (q' := some ⟨q0 w + 3, by cases w <;> simp [q0]⟩)
        (fun s1 s2 h => jStep2s (k := k) w s1 s2 _ (h.trans hs)) (by convert h3 using 2; all_goals first | rfl | (simp; done) | (push_cast; ring1) | (simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | (simp; ring1) | omega)
      exact runs_of_eq h4 (by omega)
  -- rewind loop at position n - 1
  have rew : ∀ n : ℕ, n ≤ o.length →
      Runs (jTM k) (jc F0 P0 w (some ⟨q0 w + 1, by cases w <;> simp [q0]⟩) ip ((n : ℤ) - 1) out)
        (t' + (2 * o.length + 1) + (n + 1)) f := by
    intro n
    induction n with
    | zero =>
      intro _
      have hs : F0 (idx k w) ((0 : ℕ) - 1 : ℤ) = none := by rw [hF]; rfl
      have := emit o.length 0 out (by omega) (by simp)
      refine j_cons F0 P0 w ip (d := 1) (o := none) (q' := some ⟨q0 w + 2, by cases w <;> simp [q0]⟩)
        (fun s1 s2 h => jStep1n (k := k) w s1 s2 (h.trans hs)) ?_
      convert this using 2; all_goals first | rfl | (simp; done) | (push_cast; ring1) | (simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | (simp; ring1) | omega
    | succ n ih =>
      intro hn
      have hs : F0 (idx k w) (((n + 1 : ℕ) : ℤ) - 1) = some o[n] := by
        rw [hF, show ((n + 1 : ℕ) : ℤ) - 1 = ((n : ℕ) : ℤ) by push_cast; ring, tapeOfList_ofNat]
        simp [List.getElem?_eq_getElem (show n < o.length by omega)]
      have h1 := j_cons F0 P0 w ip (q := ⟨q0 w + 1, by cases w <;> simp [q0]⟩)
        (p := ((n + 1 : ℕ) : ℤ) - 1) (out := out) (d := -1) (o := none)
        (q' := some ⟨q0 w + 1, by cases w <;> simp [q0]⟩)
        (fun s1 s2 h => jStep1s (k := k) w s1 s2 _ (h.trans hs))
        (by convert ih (by omega) using 2; all_goals first | rfl | (simp; done) | (push_cast; ring1) | (simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | (simp; ring1) | omega)
      exact runs_of_eq h1 (by omega)
  have h0 := j_cons F0 P0 w ip (q := ⟨q0 w, by cases w <;> simp [q0]⟩) (p := o.length) (out := out)
    (d := -1) (o := none) (q' := some ⟨q0 w + 1, by cases w <;> simp [q0]⟩)
    (fun s1 s2 _ => jStep0 (k := k) w s1 s2) (by convert rew o.length le_rfl using 2; all_goals first | rfl | (simp; done) | (push_cast; ring1) | (simp only [SignType.coe_one, SignType.coe_neg, SignType.coe_zero]; push_cast; ring1) | (simp; ring1) | omega)
  exact runs_of_eq h0 (by omega)

/-- **The emission runs** from the ends of the two buffers to the output `encodeTuple [o₁, o₂]`. -/
theorem runs_jTM (o₁ o₂ : List Bool) (h1 : F0 (idx k false) = tapeOfList o₁)
    (h2 : F0 (idx k true) = tapeOfList o₂) (hp1 : P0 (idx k false) = o₁.length)
    (hp2 : P0 (idx k true) = o₂.length) :
    ∃ t, t ≤ 3 * o₁.length + 3 * o₂.length + 6 ∧
      Runs (jTM k) (bc (some 0) ip F0 P0 []) t (bc none ip F0 P0 (encodeTuple [o₁, o₂])) := by
  obtain ⟨t₂, ht₂, hB₂⟩ := runs_block F0 P0 true ip o₂ h2 (MultiTapeTM.frame o₁)
  obtain ⟨t₁, ht₁, hB₁⟩ := runs_block F0 P0 false ip o₁ h1 []
  have r₂ := hB₂ (t' := 0) (f := jc F0 P0 true (qEnd true) ip o₂.length
    (MultiTapeTM.frame o₁ ++ MultiTapeTM.frame o₂)) (fun h => by simp [qEnd] at h)
    (fun _ => ⟨rfl, rfl⟩)
  have r₁ := hB₁ (t' := 0 + t₂) (f := jc F0 P0 true (qEnd true) ip o₂.length
    (MultiTapeTM.frame o₁ ++ MultiTapeTM.frame o₂)) (fun _ => by
      convert r₂ using 1
      rw [← hp1, ← hp2, jc_self, jc_self]; rfl) (fun h => by simp [qEnd] at h)
  refine ⟨0 + t₂ + t₁, by omega, ?_⟩
  have e1 : jc F0 P0 false (some (⟨q0 false, by simp [q0]⟩ : Fin 8)) ip (o₁.length : ℤ) [] =
      bc (some 0) ip F0 P0 [] := by rw [← hp1, jc_self]; rfl
  have e2 : jc F0 P0 true (qEnd true) ip (o₂.length : ℤ)
      (MultiTapeTM.frame o₁ ++ MultiTapeTM.frame o₂) = bc none ip F0 P0 (encodeTuple [o₁, o₂]) := by
    rw [← hp2, jc_self]
    simp [qEnd, Tape.Prog.encodeTuple_cons, Tape.Prog.encodeTuple_nil]
  rw [← e1, ← e2]
  simpa using r₁

end Runs

end Pipe
end Foundations
