import Definitions.Def_Foundations_SchnorrID_SimNLay

/-!
# Schnorr identification: the verifier-finish parsing phases of the closed simulator

Support for `Foundations.SchnorrID.machSim_exists` (Boneh–Shoup v0.6, proof of Theorem 19.1).
The phases `8 – 22` of `SimN.simN` (`Def_Foundations_SchnorrID_SimN`), run when `A` makes a
channel-`2` query after the attempt, with its query word `w` on the buffer:

* `finZ_eq_some_iff`: the well-formed finish words for the verifier `0` are `false :: frame z`;
* `scanAcc`, `scanRej`: the automaton (phases `11 – 13`) accepts exactly frames;
* **`parse_rej`** (`ParseRej`): if `finZ w = none`, at most `4 |w| + 7` coin-independent steps
  (rewind, scan, to the end, erase) resume the simulation with an empty buffer;
* **`parse_acc`** (`ParseAcc`): if `w = false :: frame z`, at most `4 |w| + 3 |c| + 12`
  coin-independent steps (rewind, scan, rewind `chl`, emit `frame c` (`emitLoop`), rewind the
  buffer, copy `frame z` (`copyLoop`)) halt with the output `encodeTuple [c, z]`.
-/

namespace Foundations
namespace SchnorrID
namespace SimN

open SigabaNeo Cslib Turing MultiTapeMachine StopSim

variable {A : Machine 3} {ℓ Tc : ℕ} {full : Bool} {y : List Bool}

theorem ph_mv (j j' : Fin 23) (ob ob' : Option Bool) (cx : Ctx A) (X : Fin (nT A.tapes))
    (d : SignType) (o : Option Bool) (ip : Fin (y.length + 2)) (F : Fin (nT A.tapes) → ℤ → Option Bool)
    (P : Fin (nT A.tapes) → ℤ) (out : List Bool)
    (h : phTr (ℓ := ℓ) (Tc := Tc) j ob cx (fun i => F i (P i)) =
      ins 0 (on1 X none d) o (some (sPh j' ob' cx))) (b : Bool) :
    stepB (simN A ℓ Tc full) b (ncfg (some (sPh j ob cx)) ip F P out) =
      ncfg (some (sPh j' ob' cx)) ip F (Function.update P X (P X + d)) (out ++ o.toList) := by
  rw [stepB_ncfg (simN A ℓ Tc full) b (sPh j ob cx) ip F P out 0 (onT X none d) o _ h, onT_F, onT_P]
  simp [Compose.upd, moveInputPos_zero]

theorem ph_no (j : Fin 23) (ob : Option Bool) (cx : Ctx A) (q' : Option (NS A ℓ Tc))
    (o : Option Bool) (ip : Fin (y.length + 2)) (F : Fin (nT A.tapes) → ℤ → Option Bool)
    (P : Fin (nT A.tapes) → ℤ) (out : List Bool)
    (h : phTr (ℓ := ℓ) (Tc := Tc) j ob cx (fun i => F i (P i)) = ins 0 noW o q') (b : Bool) :
    stepB (simN A ℓ Tc full) b (ncfg (some (sPh j ob cx)) ip F P out) =
      ncfg q' ip F P (out ++ o.toList) := by
  rw [stepB_ncfg (simN A ℓ Tc full) b (sPh j ob cx) ip F P out 0 noW o q' h]
  simp [Compose.upd, moveInputPos_zero, noW]

theorem tape_at (pre r : List Bool) :
    tapeOfList (pre ++ r) ((pre.length : ℕ) : ℤ) = r.head? := by
  rw [tapeOfList_ofNat, List.getElem?_append_right le_rfl, Nat.sub_self]
  cases r <;> rfl

theorem tape_end (w : List Bool) : tapeOfList w ((w.length : ℕ) : ℤ) = none := by
  rw [tapeOfList_ofNat]; simp

theorem buf_ne_chl {kA : ℕ} : tBuf kA ≠ tChl kA := by
  simp [tBuf, tChl, Fin.ext_iff]

theorem stopN_ph (j : Fin 23) (ob : Option Bool) (cx : Ctx A) :
    stopN (sPh (ℓ := ℓ) (Tc := Tc) j ob cx) = false := rfl

section Scan

variable (cx : Ctx A) (ip : Fin (y.length + 2)) (F : Fin (nT A.tapes) → ℤ → Option Bool)
  (P : Fin (nT A.tapes) → ℤ) (out : List Bool)

/-- A phase configuration with the buffer head at `pos`. -/
abbrev G (j : Fin 23) (ob : Option Bool) (pos : ℤ) : Config (nT A.tapes) Bool (NS A ℓ Tc) Empty y :=
  ncfg (some (sPh j ob cx)) ip F (Function.update P (tBuf A.tapes) pos) out

theorem g_mv (j j' : Fin 23) (ob ob' : Option Bool) (d : SignType) (pos : ℤ)
    (h : phTr (ℓ := ℓ) (Tc := Tc) j ob cx
      (fun i => F i (Function.update P (tBuf A.tapes) pos i)) =
      ins 0 (on1 (tBuf A.tapes) none d) none (some (sPh j' ob' cx))) (b : Bool) :
    stepB (simN A ℓ Tc full) b (G (ℓ := ℓ) (Tc := Tc) cx ip F P out j ob pos) =
      G (ℓ := ℓ) (Tc := Tc) cx ip F P out j' ob' (pos + d) := by
  rw [G, ph_mv j j' ob ob' cx _ d none ip F _ out h b]
  simp

theorem g_no (j j' : Fin 23) (ob ob' : Option Bool) (pos : ℤ)
    (h : phTr (ℓ := ℓ) (Tc := Tc) j ob cx
      (fun i => F i (Function.update P (tBuf A.tapes) pos i)) =
      ins 0 noW none (some (sPh j' ob' cx))) (b : Bool) :
    stepB (simN A ℓ Tc full) b (G (ℓ := ℓ) (Tc := Tc) cx ip F P out j ob pos) =
      G (ℓ := ℓ) (Tc := Tc) cx ip F P out j' ob' pos := by
  rw [G, ph_no j ob cx _ none ip F _ out h b]
  simp

variable {F}

/-- The automaton accepts a frame. -/
theorem scanAcc : ∀ (z pre : List Bool), F (tBuf A.tapes) = tapeOfList (pre ++ MultiTapeTM.frame z) →
    DetPath (simN A ℓ Tc full) stopN (2 * z.length + 2)
      (G (ℓ := ℓ) (Tc := Tc) cx ip F P out 11 none (pre.length : ℕ))
      (G (ℓ := ℓ) (Tc := Tc) cx ip F P out 15 none ((pre ++ MultiTapeTM.frame z).length : ℕ)) := by
  intro z
  induction z with
  | nil =>
    intro pre hF
    rw [frame_nil] at hF
    have h1 : tapeOfList (pre ++ [false]) ((pre.length : ℕ) : ℤ) = some false := by
      rw [tape_at]; rfl
    have h2 : tapeOfList (pre ++ [false]) (((pre.length : ℕ) : ℤ) + 1) = none := by
      have := tape_end (pre ++ [false])
      simpa using this
    refine detPath_succ _ _ 1 _ _ _ _ rfl rfl (fun b => g_mv cx ip F P out 11 13 none none 1 _ ?_ b) ?_
    · simp [phTr, hF, h1]
    · refine detPath_succ _ _ 0 _ _ _ _ rfl rfl (fun b => g_no cx ip F P out 13 15 none none _ ?_ b) ?_
      · simp [phTr, hF, h2]
      · show _ = _
        simp
  | cons v z ih =>
    intro pre hF
    have hfr : MultiTapeTM.frame (v :: z) = true :: v :: MultiTapeTM.frame z := rfl
    have ih' := ih (pre ++ [true, v]) (by rw [hF, hfr]; simp)
    rw [hfr] at hF
    have h1 : tapeOfList (pre ++ true :: v :: MultiTapeTM.frame z) ((pre.length : ℕ) : ℤ) =
        some true := by
      rw [tape_at]; rfl
    have h2 : tapeOfList (pre ++ true :: v :: MultiTapeTM.frame z) (((pre.length : ℕ) : ℤ) + 1) =
        some v := by
      have := tape_at (pre ++ [true]) (v :: MultiTapeTM.frame z)
      simpa using this
    rw [show 2 * (v :: z).length + 2 = (2 * z.length + 2) + 1 + 1 by simp; ring]
    refine detPath_succ _ _ _ _ _ _ _ rfl rfl (fun b => g_mv cx ip F P out 11 12 none none 1 _ ?_ b) ?_
    · simp [phTr, hF, h1]
    · refine detPath_succ _ _ _ _ _ _ _ rfl rfl (fun b => g_mv cx ip F P out 12 11 none none 1 _ ?_ b) ?_
      · simp [phTr, hF, h2]
      · convert ih' using 2
        all_goals (try simp [hfr]); (try ring)

/-- The automaton rejects a word that is not a frame. -/
theorem scanRej : ∀ (r pre : List Bool), (¬∃ z, r = MultiTapeTM.frame z) →
    F (tBuf A.tapes) = tapeOfList (pre ++ r) →
    ∃ (n pos : ℕ), n ≤ r.length + 1 ∧ pos ≤ (pre ++ r).length ∧
      DetPath (simN A ℓ Tc full) stopN n
        (G (ℓ := ℓ) (Tc := Tc) cx ip F P out 11 none (pre.length : ℕ))
        (G (ℓ := ℓ) (Tc := Tc) cx ip F P out 14 none (pos : ℕ))
  | [], pre, _, hF => by
    have h1 : tapeOfList (pre ++ []) ((pre.length : ℕ) : ℤ) = none := by rw [tape_at]; rfl
    refine ⟨1, pre.length, by simp, by simp, ?_⟩
    refine detPath_succ _ _ 0 _ _ _ _ rfl rfl (fun b => g_no cx ip F P out 11 14 none none _ ?_ b) rfl
    simp only [List.append_nil] at h1 hF
    simp [phTr, hF, h1]
  | [true], pre, _, hF => by
    have h1 : tapeOfList (pre ++ [true]) ((pre.length : ℕ) : ℤ) = some true := by rw [tape_at]; rfl
    have h2 : tapeOfList (pre ++ [true]) (((pre.length : ℕ) : ℤ) + 1) = none := by
      have := tape_end (pre ++ [true]); simpa using this
    refine ⟨2, pre.length + 1, by simp, by simp, ?_⟩
    refine detPath_succ _ _ 1 _ _ _ _ rfl rfl (fun b => g_mv cx ip F P out 11 12 none none 1 _ ?_ b) ?_
    · simp [phTr, hF, h1]
    · refine detPath_succ _ _ 0 _ _ _ _ rfl rfl (fun b => g_no cx ip F P out 12 14 none none _ ?_ b) ?_
      · simp [phTr, hF, h2]
      · show _ = _; simp
  | true :: v :: r', pre, hr, hF => by
    have hr' : ¬∃ z, r' = MultiTapeTM.frame z := by
      rintro ⟨z, rfl⟩; exact hr ⟨v :: z, rfl⟩
    have h1 : tapeOfList (pre ++ true :: v :: r') ((pre.length : ℕ) : ℤ) = some true := by
      rw [tape_at]; rfl
    have h2 : tapeOfList (pre ++ true :: v :: r') (((pre.length : ℕ) : ℤ) + 1) = some v := by
      have := tape_at (pre ++ [true]) (v :: r'); simpa using this
    obtain ⟨n, pos, hn, hpos, hd⟩ := scanRej r' (pre ++ [true, v]) hr' (by rw [hF]; simp)
    refine ⟨n + 1 + 1, pos, by simp; omega, by simpa using hpos, ?_⟩
    refine detPath_succ _ _ _ _ _ _ _ rfl rfl (fun b => g_mv cx ip F P out 11 12 none none 1 _ ?_ b) ?_
    · simp [phTr, hF, h1]
    · refine detPath_succ _ _ _ _ _ _ _ rfl rfl (fun b => g_mv cx ip F P out 12 11 none none 1 _ ?_ b) ?_
      · simp [phTr, hF, h2]
      · convert hd using 2
        simp; ring
  | [false], _, hr, _ => absurd ⟨[], rfl⟩ hr
  | false :: x :: r', pre, _, hF => by
    have h1 : tapeOfList (pre ++ false :: x :: r') ((pre.length : ℕ) : ℤ) = some false := by
      rw [tape_at]; rfl
    have h2 : tapeOfList (pre ++ false :: x :: r') (((pre.length : ℕ) : ℤ) + 1) = some x := by
      have := tape_at (pre ++ [false]) (x :: r'); simpa using this
    refine ⟨2, pre.length + 1, by simp, by simp, ?_⟩
    refine detPath_succ _ _ 1 _ _ _ _ rfl rfl (fun b => g_mv cx ip F P out 11 13 none none 1 _ ?_ b) ?_
    · simp [phTr, hF, h1]
    · refine detPath_succ _ _ 0 _ _ _ _ rfl rfl (fun b => g_no cx ip F P out 13 14 none none _ ?_ b) ?_
      · simp [phTr, hF, h2]
      · show _ = _; simp

/-- After a rejection: to the end of the buffer. -/
theorem fwdEnd (w : List Bool) (hF : F (tBuf A.tapes) = tapeOfList w) :
    ∀ (k pos : ℕ), pos + k = w.length →
      DetPath (simN A ℓ Tc full) stopN (k + 1)
        (G (ℓ := ℓ) (Tc := Tc) cx ip F P out 14 none (pos : ℕ))
        (G (ℓ := ℓ) (Tc := Tc) cx ip F P out 0 none (w.length : ℕ)) := by
  intro k
  induction k with
  | zero =>
    intro pos hp
    simp only [Nat.add_zero] at hp; subst hp
    refine detPath_succ _ _ 0 _ _ _ _ rfl rfl (fun b => g_no cx ip F P out 14 0 none none _ ?_ b) rfl
    simp [phTr, hF, tape_end]
  | succ k ih =>
    intro pos hp
    have h1 : tapeOfList w ((pos : ℕ) : ℤ) ≠ none := by
      rw [Ne, tapeOfList_eq_none_iff]; omega
    refine detPath_succ _ _ _ _ _ _ _ rfl rfl (fun b => g_mv cx ip F P out 14 14 none none 1 _ ?_ b)
      ?_
    · simp [phTr, hF]; omega
    · have := ih (pos + 1) (by omega)
      convert this using 2
      push_cast; rfl

end Scan

/-! ### Verifier-finish words -/

theorem decodeArgs_some {n : ℕ} {w : List Bool} {xs : List (List Bool)}
    (h : decodeArgs n w = some xs) : encodeTuple xs = w := by
  unfold decodeArgs at h
  split_ifs at h with hh
  obtain rfl := Option.some.inj h
  exact (Classical.choose_spec hh).2

theorem encodeTuple_fin (z : List Bool) :
    encodeTuple [[], z] = false :: MultiTapeTM.frame z := by
  simp [encodeTuple, frame_nil]

/-- **The well-formed verifier-finish words** for the verifier `0` are `false :: frame z`. -/
theorem finZ_eq_some_iff (w z : List Bool) :
    finZ w = some z ↔ w = false :: MultiTapeTM.frame z := by
  constructor
  · intro h
    unfold finZ at h
    split at h
    · rename_i jw z' hd
      split_ifs at h with hj
      obtain rfl := Option.some.inj h
      have hjw : jw = [] := (decodeIndex_eq_zero hj).1 rfl
      subst hjw
      rw [← decodeArgs_some hd, encodeTuple_fin]
    · simp at h
  · rintro rfl
    rw [finZ, ← encodeTuple_fin, show (2 : ℕ) = [[], z].length from rfl, decodeArgs_encodeTuple']
    simp [ID.decodeIndex, unary]

/-! ### Rejection -/

section Rej

variable (cx : Ctx A) (ip : Fin (y.length + 2)) (F : Fin (nT A.tapes) → ℤ → Option Bool)
  (P : Fin (nT A.tapes) → ℤ) (out : List Bool)

theorem tr8 : ∀ x w b, (simN A ℓ Tc full).tr (sPh 8 none cx) x w (fun e => e.elim) b =
    insS 0 (onT (tBuf A.tapes) none (-1)) none (some (sPh 9 none cx)) := fun _ _ _ => rfl

theorem tr9 : ∀ x w b, (simN A ℓ Tc full).tr (sPh 9 none cx) x w (fun e => e.elim) b =
    if w (tBuf A.tapes) = none then insS 0 (onT (tBuf A.tapes) none 1) none (some (sPh 10 none cx))
    else insS 0 (onT (tBuf A.tapes) none (-1)) none (some (sPh 9 none cx)) := fun _ _ _ => rfl

theorem tr0 : ∀ x w b, (simN A ℓ Tc full).tr (sPh 0 none cx) x w (fun e => e.elim) b =
    insS 0 (onT (tBuf A.tapes) none (-1)) none (some (sPh 1 none cx)) := fun _ _ _ => rfl

theorem tr1 : ∀ x w b, (simN A ℓ Tc full).tr (sPh 1 none cx) x w (fun e => e.elim) b =
    if w (tBuf A.tapes) = none then
      insS 0 (onT (tBuf A.tapes) none 1) none (some (sSim cx.1 cx.2.1 cx.2.2 none))
    else insS 0 (onT (tBuf A.tapes) (some none) (-1)) none (some (sPh 1 none cx)) :=
  fun _ _ _ => rfl

/-- **Parsing a rejected word.** -/
theorem parse_rej (A : Machine 3) (ℓ Tc : ℕ) (full : Bool) : ParseRej A ℓ Tc full := by
  intro cx y ip F P out w hw hF hP
  have hrew := rewind_runs (simN A ℓ Tc full) stopN (tBuf A.tapes) (sPh 8 none cx) (sPh 9 none cx)
    (sPh 10 none cx) rfl rfl (tr8 cx) (tr9 cx) ip F P out w hF w.length le_rfl hP
  have hers := erase_runs (simN A ℓ Tc full) stopN (tBuf A.tapes) (sPh 0 none cx) (sPh 1 none cx)
    (sSim cx.1 cx.2.1 cx.2.2 none) rfl rfl (tr0 cx) (tr1 cx) ip F
    (Function.update P (tBuf A.tapes) (w.length : ℕ)) out w hF (by simp)
  rw [Function.update_idem] at hers
  -- from phase `10` at cell `0` to phase `14`
  have h10 : ∃ (n pos : ℕ), n ≤ w.length + 1 ∧ pos ≤ w.length ∧
      DetPath (simN A ℓ Tc full) stopN n (G (ℓ := ℓ) (Tc := Tc) cx ip F P out 10 none 0)
        (G (ℓ := ℓ) (Tc := Tc) cx ip F P out 14 none (pos : ℕ)) := by
    by_cases hw0 : w.head? = some false
    · obtain ⟨r, rfl⟩ : ∃ r, w = false :: r := by
        cases w with
        | nil => simp at hw0
        | cons x r => simp at hw0; exact ⟨r, by rw [hw0]⟩
      have hr : ¬∃ z, r = MultiTapeTM.frame z := by
        rintro ⟨z, rfl⟩
        rw [(finZ_eq_some_iff _ z).2 rfl] at hw; simp at hw
      obtain ⟨n, pos, hn, hpos, hd⟩ := scanRej cx ip P out r [false] hr hF
      refine ⟨n + 1, pos, by simp; omega, by simpa using hpos, ?_⟩
      refine detPath_succ _ _ _ _ _ _ _ rfl rfl
        (fun b => g_mv cx ip F P out 10 11 none none 1 _ ?_ b) ?_
      · simp [phTr, hF, tapeOfList_zero]
      · simpa using hd
    · refine ⟨1, 0, by simp, by simp, ?_⟩
      refine detPath_succ _ _ 0 _ _ _ _ rfl rfl
        (fun b => g_no cx ip F P out 10 14 none none _ ?_ b) rfl
      have : tapeOfList w 0 ≠ some false := by rwa [tapeOfList_zero]
      simp [phTr, hF, this]
  obtain ⟨n, pos, hn, hpos, hd⟩ := h10
  have hf := fwdEnd (ℓ := ℓ) (Tc := Tc) (full := full) cx ip P out w hF (w.length - pos) pos (by omega)
  refine ⟨(w.length + 2) + (n + ((w.length - pos + 1) + (w.length + 2))), by omega, ?_⟩
  refine detPath_trans _ _ _ _ _ _ _ hrew ?_
  refine detPath_trans _ _ _ _ _ _ _ hd ?_
  exact detPath_trans _ _ _ _ _ _ _ hf hers

end Rej

/-! ### Acceptance -/

section Acc

variable (cx : Ctx A) (ip : Fin (y.length + 2)) (F : Fin (nT A.tapes) → ℤ → Option Bool)

/-- Writing `frame r` for the rest `r` of the challenge. -/
theorem emitLoop (Q : Fin (nT A.tapes) → ℤ) : ∀ (r pre out : List Bool),
    F (tChl A.tapes) = tapeOfList (pre ++ r) →
    DetPath (simN A ℓ Tc full) stopN (2 * r.length + 1)
      (ncfg (some (sPh 17 none cx)) ip F (Function.update Q (tChl A.tapes) (pre.length : ℕ)) out)
      (ncfg (some (sPh 19 none cx)) ip F (Function.update Q (tChl A.tapes) ((pre ++ r).length : ℕ))
        (out ++ MultiTapeTM.frame r)) := by
  intro r
  induction r with
  | nil =>
    intro pre out hF
    have h1 : tapeOfList (pre ++ []) ((pre.length : ℕ) : ℤ) = none := by rw [tape_at]; rfl
    simp only [List.append_nil] at h1 hF ⊢
    refine detPath_succ _ _ 0 _ _ _ _ rfl rfl
      (fun b => ph_no 17 none cx _ (some false) ip F _ out ?_ b) rfl
    simp [phTr, hF, h1]
  | cons v r ih =>
    intro pre out hF
    have h1 : tapeOfList (pre ++ v :: r) ((pre.length : ℕ) : ℤ) = some v := by rw [tape_at]; rfl
    have ih' := ih (pre ++ [v]) (out ++ [true, v]) (by rw [hF]; simp)
    rw [show 2 * (v :: r).length + 1 = (2 * r.length + 1) + 1 + 1 by simp; ring]
    refine detPath_succ _ _ _ _ _ _ _ rfl rfl
      (fun b => ph_no 17 none cx (some (sPh 18 (some v) cx)) (some true) ip F _ out ?_ b) ?_
    · simp [phTr, hF, h1]
    · refine detPath_succ _ _ _ _ _ _ _ rfl rfl
        (fun b => ph_mv 18 17 (some v) none cx (tChl A.tapes) 1 (some v) ip F _ _ ?_ b) ?_
      · simp [phTr]
      · convert ih' using 2
        all_goals (first | (simp [MultiTapeTM.frame]; done) | (simp; ring))

/-- Copying the rest `r` of the buffer to the output, then halting. -/
theorem copyLoop (Q : Fin (nT A.tapes) → ℤ) : ∀ (r pre out : List Bool),
    F (tBuf A.tapes) = tapeOfList (pre ++ r) →
    DetPath (simN A ℓ Tc full) stopN (r.length + 1)
      (ncfg (some (sPh 22 none cx)) ip F (Function.update Q (tBuf A.tapes) (pre.length : ℕ)) out)
      (ncfg none ip F (Function.update Q (tBuf A.tapes) ((pre ++ r).length : ℕ)) (out ++ r)) := by
  intro r
  induction r with
  | nil =>
    intro pre out hF
    have h1 : tapeOfList (pre ++ []) ((pre.length : ℕ) : ℤ) = none := by rw [tape_at]; rfl
    simp only [List.append_nil] at h1 hF ⊢
    refine detPath_succ _ _ 0 _ _ _ _ rfl rfl (fun b => ph_no 22 none cx none none ip F _ out ?_ b) ?_
    · simp [phTr, hF, h1]
    · show _ = _; simp
  | cons v r ih =>
    intro pre out hF
    have h1 : tapeOfList (pre ++ v :: r) ((pre.length : ℕ) : ℤ) = some v := by rw [tape_at]; rfl
    have ih' := ih (pre ++ [v]) (out ++ [v]) (by rw [hF]; simp)
    rw [show (v :: r).length + 1 = (r.length + 1) + 1 by simp]
    refine detPath_succ _ _ _ _ _ _ _ rfl rfl
      (fun b => ph_mv 22 22 none none cx (tBuf A.tapes) 1 (some v) ip F _ out ?_ b) ?_
    · simp [phTr, hF, h1]
    · convert ih' using 2
      all_goals (first | (simp; done) | (simp; ring))

theorem tr15 : ∀ x w b, (simN A ℓ Tc full).tr (sPh 15 none cx) x w (fun e => e.elim) b =
    insS 0 (onT (tChl A.tapes) none (-1)) none (some (sPh 16 none cx)) := fun _ _ _ => rfl

theorem tr16 : ∀ x w b, (simN A ℓ Tc full).tr (sPh 16 none cx) x w (fun e => e.elim) b =
    if w (tChl A.tapes) = none then insS 0 (onT (tChl A.tapes) none 1) none (some (sPh 17 none cx))
    else insS 0 (onT (tChl A.tapes) none (-1)) none (some (sPh 16 none cx)) := fun _ _ _ => rfl

theorem tr19 : ∀ x w b, (simN A ℓ Tc full).tr (sPh 19 none cx) x w (fun e => e.elim) b =
    insS 0 (onT (tBuf A.tapes) none (-1)) none (some (sPh 20 none cx)) := fun _ _ _ => rfl

theorem tr20 : ∀ x w b, (simN A ℓ Tc full).tr (sPh 20 none cx) x w (fun e => e.elim) b =
    if w (tBuf A.tapes) = none then insS 0 (onT (tBuf A.tapes) none 1) none (some (sPh 21 none cx))
    else insS 0 (onT (tBuf A.tapes) none (-1)) none (some (sPh 20 none cx)) := fun _ _ _ => rfl

/-- **Parsing an accepted word.** -/
theorem parse_acc (A : Machine 3) (ℓ Tc : ℕ) (full : Bool) : ParseAcc A ℓ Tc full := by
  intro cx y ip F P z cl hF hP hC hPC
  have hBC := buf_ne_chl (kA := A.tapes)
  set w := false :: MultiTapeTM.frame z with hw
  have hrew := rewind_runs (simN A ℓ Tc full) stopN (tBuf A.tapes) (sPh 8 none cx) (sPh 9 none cx)
    (sPh 10 none cx) rfl rfl (tr8 cx) (tr9 cx) ip F P [] w hF w.length le_rfl hP
  have hsc := scanAcc (ℓ := ℓ) (Tc := Tc) (full := full) cx ip P [] z [false] hF
  have h10 : DetPath (simN A ℓ Tc full) stopN (1 + (2 * z.length + 2))
      (G (ℓ := ℓ) (Tc := Tc) cx ip F P [] 10 none 0)
      (G (ℓ := ℓ) (Tc := Tc) cx ip F P [] 15 none (w.length : ℕ)) := by
    rw [Nat.add_comm]
    refine detPath_succ _ _ _ _ _ _ _ rfl rfl
      (fun b => g_mv cx ip F P [] 10 11 none none 1 _ ?_ b) ?_
    · simp [phTr, hF, hw, tapeOfList_zero]
    · have hl : ((w.length : ℕ) : ℤ) = 2 * z.length + 1 + 1 := by simp [hw]
      rw [hl]; simpa using hsc
  have hrc := rewind_runs (simN A ℓ Tc full) stopN (tChl A.tapes) (sPh 15 none cx) (sPh 16 none cx)
    (sPh 17 none cx) rfl rfl (tr15 cx) (tr16 cx) ip F
    (Function.update P (tBuf A.tapes) (w.length : ℕ)) [] cl hC cl.length le_rfl
    (by rw [Function.update_of_ne hBC.symm, hPC])
  have hem := emitLoop (ℓ := ℓ) (Tc := Tc) (full := full) cx ip F
    (Function.update P (tBuf A.tapes) (w.length : ℕ)) cl [] [] (by simpa using hC)
  have hrb := rewind_runs (simN A ℓ Tc full) stopN (tBuf A.tapes) (sPh 19 none cx) (sPh 20 none cx)
    (sPh 21 none cx) rfl rfl (tr19 cx) (tr20 cx) ip F
    (Function.update (Function.update P (tBuf A.tapes) (w.length : ℕ)) (tChl A.tapes)
      ((([] : List Bool) ++ cl).length : ℕ))
    ([] ++ MultiTapeTM.frame cl) w hF w.length le_rfl
    (by rw [Function.update_of_ne hBC, Function.update_self])
  have hcp := copyLoop (ℓ := ℓ) (Tc := Tc) (full := full) cx ip F
    (Function.update (Function.update P (tBuf A.tapes) (w.length : ℕ)) (tChl A.tapes)
      ((([] : List Bool) ++ cl).length : ℕ)) (MultiTapeTM.frame z) [false]
    ([] ++ MultiTapeTM.frame cl) hF
  set Q' := Function.update (Function.update P (tBuf A.tapes) (w.length : ℕ)) (tChl A.tapes)
      ((([] : List Bool) ++ cl).length : ℕ) with hQ'
  have h21 : DetPath (simN A ℓ Tc full) stopN (1 + ((MultiTapeTM.frame z).length + 1))
      (ncfg (some (sPh 21 none cx)) ip F (Function.update Q' (tBuf A.tapes) 0)
        ([] ++ MultiTapeTM.frame cl))
      (ncfg none ip F (Function.update Q' (tBuf A.tapes)
        ((([false] : List Bool) ++ MultiTapeTM.frame z).length : ℕ))
        (([] ++ MultiTapeTM.frame cl) ++ MultiTapeTM.frame z)) := by
    rw [Nat.add_comm]
    refine detPath_succ _ _ _ _ _ _ _ rfl rfl
      (fun b => ph_mv 21 22 none none cx (tBuf A.tapes) 1 none ip F _ _ ?_ b) ?_
    · simp [phTr]
    · convert hcp using 2
      all_goals simp
  have hem' : DetPath (simN A ℓ Tc full) stopN (2 * cl.length + 1)
      (ncfg (some (sPh 17 none cx)) ip F
        (Function.update (Function.update P (tBuf A.tapes) (w.length : ℕ)) (tChl A.tapes) 0) [])
      (ncfg (some (sPh 19 none cx)) ip F Q' ([] ++ MultiTapeTM.frame cl)) := by
    convert hem using 2
  refine ⟨_, _, ?_, detPath_trans _ _ _ _ _ _ _ hrew (detPath_trans _ _ _ _ _ _ _ h10
    (detPath_trans _ _ _ _ _ _ _ hrc (detPath_trans _ _ _ _ _ _ _ hem'
    (detPath_trans _ _ _ _ _ _ _ hrb h21)))), rfl, ?_⟩
  · simp [hw]; omega
  · simp [encodeTuple]

end Acc

end SimN
end SchnorrID
end Foundations
