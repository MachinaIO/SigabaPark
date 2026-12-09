import Definitions.Def_Foundations_Lamport_Reduction
import SigabaNeoStd.Machines.Inline.Regions
import SigabaNeoStd.Machines.Inline.ProgRoutine
import SigabaNeoStd.Machines.Prog.Lookup

/-!
# The handler routines of the Lamport reduction

`Foundations.LamportR.HandlerKit p` asks for handler routines (one per channel) realizing the
joint oracle `LamportR.jointO p` of the Lamport reduction on the encoded states `encSt s` with
`InvSt p s`, within `q₀ + q₁ |query|` steps. This file builds them as compiled tape programs
(`Routine.ofXProg`) and closes `Foundations.LamportR.handlerKit_exists`.

## The programs (`hProg n tA tS`, on `14` tapes)

On the layout `(b, [], y, blank…)` (query, answer, state) with the core's glue/component layout
(`SigabaNeo.Tape.ext8`, `comp`, `Inline/Regions`):

1. `P1` copies `b` to the tapes `3`, `5` and `y` to the tapes `4`, `6`;
2. the core's table front end `cutLook n E tA` on the tapes `3`, `4`: tape `3` gets the lookup of
   the key `padW n b ++ y` in the table `tA` when `|b| ≤ n` (the answer), the empty word
   otherwise;
3. `cutLook n E tS` on the tapes `5`, `6`: the new state word, or the empty word for long
   queries;
4. `P2` moves the answer to tape `1` and, if the new state word is not empty, replaces `y` by it.

The tables list, for all words `C` of at most `n` bits and `y` of at most `E = stLen p` bits, the
answer and the new state of `jointO p` on the query `C` and the state decoded from `y`
(`tblOf`): exponentially many entries, but a constant depending only on `p`. The cut is
`n = v` for the signing channel (longer queries are not messages) and `n = 0` for the fetch
channel (only the empty query is answered).

## Main results

* `law_hProg`: the program acts as `jointO p` on the encoded states;
* `time_hProg`: within `q₀ + q₁ |b|` steps (`hq₀`, `hq₁` constants of `p`);
* `kit`: the `HandlerKit p`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.LamportH

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Foundations.Lamport Foundations.LamportR
open Foundations.Glue (decL decL_encodeTuple)

/-! ### Words and tables -/

/-- All words of at most `n` bits. -/
def wordsLe : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => [] :: (wordsLe n).flatMap fun w => [false :: w, true :: w]

theorem mem_wordsLe : ∀ {n : ℕ} {w : List Bool}, w.length ≤ n → w ∈ wordsLe n
  | 0, w, h => by
    have : w = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp [wordsLe]
  | n + 1, [], _ => by simp [wordsLe]
  | n + 1, b :: w, h => by
    simp only [wordsLe, List.mem_cons, List.mem_flatMap]
    right
    refine ⟨w, mem_wordsLe (by simp at h; omega), ?_⟩
    cases b <;> simp

theorem length_le_of_mem_wordsLe : ∀ {n : ℕ} {w : List Bool}, w ∈ wordsLe n → w.length ≤ n
  | 0, w, h => by simp [wordsLe] at h; simp [h]
  | n + 1, w, h => by
    simp only [wordsLe, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨u, hu, hw⟩
    · simp
    · have := length_le_of_mem_wordsLe hu
      simp at hw
      rcases hw with rfl | rfl <;> simp <;> omega

/-- The table of a function of the cut query and the state word. -/
def tblOf (n E : ℕ) (F : List Bool → List Bool → List Bool) : List (List Bool × List Bool) :=
  (wordsLe n).flatMap fun C => (wordsLe E).map fun y => (padW n C ++ y, F C y)

theorem lookupV_eq (dv key v : List Bool) : ∀ tbl : List (List Bool × List Bool),
    (∃ e ∈ tbl, e.1 = key) → (∀ e ∈ tbl, e.1 = key → e.2 = v) → lookupV tbl dv key = v
  | [], ⟨e, he, _⟩, _ => absurd he (by simp)
  | e :: t, hex, hall => by
    rw [lookupV]
    split_ifs with h
    · exact hall e (by simp) h.symm
    · obtain ⟨e', he', hk⟩ := hex
      rcases List.mem_cons.1 he' with rfl | he'
      · exact absurd hk.symm h
      · exact lookupV_eq dv key v t ⟨e', he', hk⟩
          (fun e'' h1 h2 => hall e'' (List.mem_cons_of_mem _ h1) h2)

theorem lookupV_tblOf (n E : ℕ) (F : List Bool → List Bool → List Bool) (dv C y : List Bool)
    (hC : C.length ≤ n) (hy : y.length ≤ E) :
    lookupV (tblOf n E F) dv (padW n C ++ y) = F C y := by
  refine lookupV_eq dv _ _ _ ⟨(padW n C ++ y, F C y), ?_, rfl⟩ ?_
  · simp only [tblOf, List.mem_flatMap, List.mem_map]
    exact ⟨C, mem_wordsLe hC, y, mem_wordsLe hy, rfl⟩
  · intro e he hk
    simp only [tblOf, List.mem_flatMap, List.mem_map] at he
    obtain ⟨C', hC', y', -, rfl⟩ := he
    have hl : (padW n C').length = (padW n C).length := by simp
    obtain ⟨h1, h2⟩ := List.append_inj hk hl
    rw [padW_inj (length_le_of_mem_wordsLe hC') hC h1, h2]

/-! ### The joint oracle as a function -/

variable (p : Params)

/-- The joint oracle, deterministically. -/
noncomputable def jointF (o : Fin 2) (b : List Bool) (s : St) : List Bool × St :=
  if o = 1 then (if b = [] then (s.1, s) else ([], s))
  else if Signature.IsMsg (sigParams p) b ∧ s.2.2.2 = false then
    (simAns s.2.1 s.2.2.1 b, (s.1, s.2.1, s.2.2.1, true))
  else ([], s)

theorem jointO_eq (o : Fin 2) (b : List Bool) (s : St) :
    jointO p (o, b) s = PMF.pure (jointF p o b s) := by
  unfold jointO jointF
  split_ifs <;> rfl

theorem encSt_injective {s s' : St} (h : encSt s = encSt s') : s = s' := by
  have h' := congrArg decL h
  simp only [encSt, decL_encodeTuple, List.cons.injEq] at h'
  obtain ⟨h1, h2, h3, h4, -⟩ := h'
  have h3' := congrArg decL h3
  simp only [decL_encodeTuple] at h3'
  have h2' := congrArg List.length h2
  simp only [List.length_replicate] at h2'
  simp only [List.cons.injEq, and_true] at h4
  obtain ⟨a, j, xs, fl⟩ := s
  obtain ⟨a', j', xs', fl'⟩ := s'
  simp only at h1 h2' h3' h4
  subst h1 h2' h3' h4
  rfl

theorem encSt_ne_nil (s : St) : encSt s ≠ [] := by
  intro h
  have := length_encSt s
  rw [h] at this
  simp at this

open Classical in
/-- The state a word encodes (among the states with the invariant). -/
noncomputable def decS (y : List Bool) : Option St :=
  if h : ∃ s, InvSt p s ∧ encSt s = y then some (Classical.choose h) else none

theorem decS_encSt (s : St) (hs : InvSt p s) : decS p (encSt s) = some s := by
  have h : ∃ s', InvSt p s' ∧ encSt s' = encSt s := ⟨s, hs, rfl⟩
  rw [decS, dif_pos h]
  exact congrArg some (encSt_injective (Classical.choose_spec h).2)

/-- The answer of the joint oracle from the state word. -/
noncomputable def ansF (o : Fin 2) (C y : List Bool) : List Bool :=
  match decS p y with
  | some s => (jointF p o C s).1
  | none => []

/-- The new state word of the joint oracle. -/
noncomputable def stF (o : Fin 2) (C y : List Bool) : List Bool :=
  match decS p y with
  | some s => encSt (jointF p o C s).2
  | none => []

/-- The cut of the queries of a channel. -/
def cutN (o : Fin 2) : ℕ := if o = 1 then 0 else p.msgLen

/-! ### The programs -/

/-- Copy the query and the state word to the tapes `3`, `5` and `4`, `6`. -/
def P1 : Prog 8 :=
  .seq (.prim (.copy 3 0)) (.seq (.prim (.copy 4 2)) (.seq (.prim (.copy 5 0)) (.prim (.copy 6 2))))

/-- Move the answer to tape `1`; replace the state word by tape `5` if it is not empty. -/
def P2 : Prog 8 :=
  .seq (.prim (.copy 1 3)) (.seq (.prim (.clear 3))
    (.ifBlank 5 (.prim (.copy 0 0)) (.seq (.prim (.copy 2 5)) (.prim (.clear 5)))))

theorem h34 : (3 : Fin 8) ≠ 4 := by decide
theorem h56 : (5 : Fin 8) ≠ 6 := by decide

/-- **The handler program** of the channel `o`. -/
noncomputable def hProg (o : Fin 2) : XProg (6 + 8) :=
  .seq (glue P1) (.seq (comp 3 4 h34 (cutLook (cutN p o) (stLen p)
      (tblOf (cutN p o) (stLen p) (ansF p o)) [] []))
    (.seq (comp 5 6 h56 (cutLook (cutN p o) (stLen p)
      (tblOf (cutN p o) (stLen p) (stF p o)) [] [])) (glue P2)))

theorem wf_hProg (o : Fin 2) : (hProg p o).WF :=
  ⟨wf_glue (by simp [P1, Prog.WF]), wf_comp (wf_cutLook _ _ _ _ _), wf_comp (wf_cutLook _ _ _ _ _),
    wf_glue (by simp [P2, Prog.WF])⟩

/-! ### The law -/

theorem law_comp_pure {R : ℕ} (p' q' : Fin 8) (hpq : p' ≠ q') (c : XProg (R + 2)) (v : Store 8)
    (r : List Bool) (hc : XProg.law c (io2 (v p') (v q') []) = PMF.pure (io2 r [] [])) :
    XProg.law (comp p' q' hpq c) (ext8 v []) =
      PMF.pure (ext8 (Function.update (Function.update v q' []) p' r) []) := by
  have := law_comp p' q' hpq c v (PMF.pure ()) (fun _ => r) (by rw [hc, PMF.pure_map])
  rw [this, PMF.pure_map]

theorem layout_eq (b a y : List Bool) :
    Inline.layout (m := 11) b a y = ext8 (R := 6) ![b, a, y, [], [], [], [], []] [] := by
  funext j
  simp only [Inline.layout, ext8]
  fin_cases j <;> simp

/-- **The handler program acts as the joint oracle** on the encoded states. -/
theorem law_hProg (o : Fin 2) (b : List Bool) (s : St) (hs : InvSt p s) :
    XProg.law (hProg p o) (Inline.layout (m := 11) b [] (encSt s)) =
      PMF.pure (Inline.layout (m := 11) b (jointF p o b s).1 (encSt (jointF p o b s).2)) := by
  have hy := length_encSt_le p s hs
  set y := encSt s with hyd
  set ansV := cutLookV (cutN p o) (stLen p) (tblOf (cutN p o) (stLen p) (ansF p o)) [] [] b y
  set stV := cutLookV (cutN p o) (stLen p) (tblOf (cutN p o) (stLen p) (stF p o)) [] [] b y
  have h1 : P1.law ![b, [], y, [], [], [], [], []] = PMF.pure ![b, [], y, b, y, b, y, []] := by
    simp only [P1, Prog.law_seq, Prog.law_prim, PMF.pure_bind, Prim.apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  have hA : XProg.law (cutLook (cutN p o) (stLen p) (tblOf (cutN p o) (stLen p) (ansF p o)) [] [])
      (io2 (R := 6) (![b, [], y, b, y, b, y, []] 3) (![b, [], y, b, y, b, y, []] 4) []) =
      PMF.pure (io2 ansV [] []) := law_cutLook _ _ _ _ _ b y hy
  have hS : XProg.law (cutLook (cutN p o) (stLen p) (tblOf (cutN p o) (stLen p) (stF p o)) [] [])
      (io2 (R := 6) ((Function.update (Function.update ![b, [], y, b, y, b, y, []] 4 []) 3 ansV) 5)
        ((Function.update (Function.update ![b, [], y, b, y, b, y, []] 4 []) 3 ansV) 6) []) =
      PMF.pure (io2 stV [] []) := law_cutLook _ _ _ _ _ b y hy
  set v3 := Function.update (Function.update (Function.update (Function.update
    ![b, [], y, b, y, b, y, []] 4 []) 3 ansV) 6 []) 5 stV with hv3
  have h2 : P2.law v3 = PMF.pure ![b, ansV, if stV = [] then y else stV, [], [], [], [], []] := by
    simp only [P2, Prog.law_seq, Prog.law_prim, PMF.pure_bind, Prim.apply, Prog.law_ifBlank]
    by_cases hst : stV = []
    · rw [if_pos (by simp [hv3, hst, Function.update_apply])]
      congr 1
      funext j
      fin_cases j <;> simp [hv3, hst, Function.update_apply]
    · rw [if_neg (by simp [hv3, hst, Function.update_apply])]
      congr 1
      funext j
      fin_cases j <;> simp [hv3, hst, Function.update_apply]
  rw [layout_eq, hProg, XProg.law_seq_pure (law_glue_pure h1),
    XProg.law_seq_pure (law_comp_pure 3 4 h34 _ _ ansV hA),
    XProg.law_seq_pure (law_comp_pure 5 6 h56 _ _ stV hS), law_glue_pure h2, layout_eq]
  -- the values
  have hdec := decS_encSt p s hs
  by_cases hb : b.length ≤ cutN p o
  · have hA' : ansV = (jointF p o b s).1 := by
      simp only [ansV, cutLookV, if_pos hb, List.take_of_length_le hy]
      rw [lookupV_tblOf _ _ _ _ _ _ hb hy, ansF, hdec]
    have hS' : stV = encSt (jointF p o b s).2 := by
      simp only [stV, cutLookV, if_pos hb, List.take_of_length_le hy]
      rw [lookupV_tblOf _ _ _ _ _ _ hb hy, stF, hdec]
    rw [hA', hS', if_neg (encSt_ne_nil _)]
  · have hA' : ansV = [] := by simp only [ansV, cutLookV, if_neg hb]
    have hS' : stV = [] := by simp only [stV, cutLookV, if_neg hb]
    have hJ : jointF p o b s = ([], s) := by
      unfold jointF cutN at *
      split_ifs at hb ⊢ with h1 h2 h3
      · exact absurd (by rw [h2]; simp) hb
      · rfl
      · exact absurd (by rw [isMsg_sigParams.1 h3.1]) hb
      · rfl
    rw [hA', hS', if_pos rfl, hJ]

/-! ### The time -/

/-- The bound on the answer word of the first lookup. -/
noncomputable def cA (o : Fin 2) : ℕ :=
  cutN p o + 1 + stLen p + (2 * stLen p + lookCount (tblOf (cutN p o) (stLen p) (ansF p o)) [] +
    ([] : List Bool).length + 12)

/-- The bound on the state word of the second lookup. -/
noncomputable def cS (o : Fin 2) : ℕ :=
  cutN p o + 1 + stLen p + (2 * stLen p + lookCount (tblOf (cutN p o) (stLen p) (stF p o)) [] +
    ([] : List Bool).length + 12)

/-- The constant part of the time of a lookup. -/
noncomputable def kLook (o : Fin 2) (tbl : List (List Bool × List Bool)) : ℕ :=
  (cutN p o + 2) * (2 * (cutN p o + 2) + 5) + 10 * (2 * (cutN p o + 11) + 5) +
    (2 * stLen p + lookCount tbl [] + ([] : List Bool).length + 12) *
      (2 * (cutN p o + 1 + stLen p + (2 * stLen p + lookCount tbl [] +
        ([] : List Bool).length + 12)) + 5)

/-- The constant part of the time of the handler program of a channel. -/
noncomputable def kCh (o : Fin 2) : ℕ :=
  4 * (2 * (stLen p + 4) + 5) + kLook p o (tblOf (cutN p o) (stLen p) (ansF p o)) +
    kLook p o (tblOf (cutN p o) (stLen p) (stF p o)) +
    6 * (2 * (stLen p + cA p o + cS p o + 6) + 5)

/-- **The constant part of the halting bound.** -/
noncomputable def hq₀ : ℕ := kCh p 0 + kCh p 1

/-- The start bounds. -/
def u0 (B E : ℕ) : Fin 8 → ℕ := ![B, 0, E, 0, 0, 0, 0, 0]

theorem time_hProg (o : Fin 2) (B : ℕ) :
    TT (R := 6) (hProg p o) (u0 B (stLen p)) (kCh p o + 60 * B) := by
  set E := stLen p with hE
  have hP1t : P1.timeBoundT (u0 B E) ≤ 4 * (2 * (B + E + 4) + 5) := by
    have := timeBoundT_le_pcount P1 (by simp [P1, LoopFree]) (u0 B E) (M := B + E) (by
      intro t; fin_cases t <;> simp [u0])
    simpa [P1, pcount] using this
  have hP1l : P1.lenBoundT (u0 B E) = ![B, 0, E, B, E, B, E, 0] := by
    funext j
    fin_cases j <;> simp [P1, Prog.lenBoundT, Prim.lenT, u0, Function.update_apply]
  have hcA := lenBoundT_cutLook (cutN p o) E (tblOf (cutN p o) E (ansF p o)) [] [] B E
  have hcS := lenBoundT_cutLook (cutN p o) E (tblOf (cutN p o) E (stF p o)) [] [] B E
  have htA := timeBoundT_cutLook (cutN p o) E (tblOf (cutN p o) E (ansF p o)) [] [] B E
  have htS := timeBoundT_cutLook (cutN p o) E (tblOf (cutN p o) E (stF p o)) [] [] B E
  set u2 := Function.update (Function.update (![B, 0, E, B, E, B, E, 0] : Fin 8 → ℕ) 4 0) 3
    (cA p o) with hu2
  set u3 := Function.update (Function.update u2 6 0) 5 (cS p o) with hu3
  have hP2t : P2.timeBoundT u3 ≤ 6 * (2 * (B + E + cA p o + cS p o + 6) + 5) := by
    have := timeBoundT_le_pcount P2 (by simp [P2, LoopFree]) u3 (M := B + E + cA p o + cS p o)
      (by intro t; fin_cases t <;> simp [hu3, hu2, Function.update_apply] <;> omega)
    simpa [P2, pcount] using this
  have h3 : TT (R := 6) (glue P2) u3 (P2.timeBoundT u3) := TT.glue' P2 u3
  have h2 := TT.seq_comp (R := 6) (u := u2) (q := glue P2) 5 6 h56
    (cutLook (cutN p o) E (tblOf (cutN p o) E (stF p o)) [] []) (A := B) (B := E) (C := cS p o)
    (by simp [hu2]) (by simp [hu2]) hcS h3
  have h1 := TT.seq_comp (R := 6) (u := ![B, 0, E, B, E, B, E, 0]) 3 4 h34
    (cutLook (cutN p o) E (tblOf (cutN p o) E (ansF p o)) [] []) (A := B) (B := E) (C := cA p o)
    (by simp) (by simp) hcA h2
  rw [← hP1l] at h1
  have h0 := TT.seq_glue (R := 6) (u := u0 B E) P1 h1
  refine h0.mono ?_
  unfold kCh
  simp only [kLook, cA, cS] at *
  simp only [hE] at *
  omega

/-! ### The kit -/

theorem runsIn_ofXProg_any {k : ℕ} (q : XProg k) (ℓ ℓ' : Fin k → ℕ) (t : ℕ) (ws : Fin k → List Bool)
    (μ : PMF (Fin k → List Bool)) (h : (Routine.ofXProg q ℓ).RunsIn t ws μ) :
    (Routine.ofXProg q ℓ').RunsIn t ws μ := h

/-- **The handler routines.** -/
noncomputable def kit : HandlerKit p where
  m := 11
  H o := Routine.ofXProg (hProg p o) (fun _ => 0)
  q₀ := hq₀ p
  q₁ := 60
  runs o b s hs := by
    rw [jointO_eq, PMF.pure_map]
    have hfits : Fits (Inline.layout (m := 11) b [] (encSt s)) (ext8 (R := 6) (u0 b.length (stLen p)) 0) := by
      rw [layout_eq]
      refine fits_ext8 fun j => ?_
      have := length_encSt_le p s hs
      fin_cases j <;> simp [u0, this]
    have hr := Routine.runs_ofXProg (hProg p o) (wf_hProg p o) _ _ hfits
    rw [law_hProg p o b s hs] at hr
    have ht := time_hProg p o b.length
    have hk : kCh p o ≤ hq₀ p := by
      unfold hq₀
      fin_cases o <;> simp
    exact runsIn_ofXProg_any _ _ _ _ _ _
      (Routine.RunsIn.mono ((Routine.runs_iff_runsIn _ _ _).1 hr) (le_trans ht (by omega)))

end Foundations.LamportH
