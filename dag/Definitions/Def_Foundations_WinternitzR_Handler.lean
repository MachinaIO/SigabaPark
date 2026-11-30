import Definitions.Def_Foundations_WinternitzR_Sim
import Definitions.Def_Foundations_LamportR_Handler

/-!
# The handler routines of the Winternitz reduction

The joint oracle `WinternitzR.jointOW p P` (`Def_Foundations_WinternitzR_Sim`) realized by
handler routines on the encoded states `LamportR.encSt s` with `InvW p s`, within
`q₀ + 60 |query|` steps (`handlesPW`), as in `Def_Foundations_LamportR_Handler`.

The program `hProgG n E FA FS` (on `14` tapes) is the program `LamportH.hProg` of the Lamport
handler with its parameters made explicit: copy the query `b` and the state word `y`, look up
`padW n b ++ y` in the tables `tblOf n E FA` (the answer) and `tblOf n E FS` (the new state word)
with the core's `cutLook` (queries longer than `n` get the empty word), and write the answer and
the new state back. `law_hProgG` and `time_hProgG` hold for every `n, E, FA, FS`.

For the Winternitz reduction, `FA`, `FS` are the answer and the new state of `jointOW p P` on
the state decoded from `y` (`ansFW`, `stFW`), with the cut `n = v` on the signing channel and
`n = 0` on the fetch channel, and `E = stLenW p`.

**Table sizes** (honestly): each table lists all pairs of a query of at most `n` bits and a state
word of at most `E = stLenW p` bits, i.e. about `2^{v+1} · 2^{E+1}` entries, where `E` is linear
in `|A's input| + N d + N (d + 1)(2 n + 1)` (the state holds the whole chain table). This is a
constant depending only on `p` and `P`, exponential in them.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.WinternitzH

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Foundations.Winternitz Foundations.WinternitzR
open Foundations.LamportH (wordsLe tblOf lookupV_tblOf P1 P2 h34 h56 law_comp_pure layout_eq u0
  runsIn_ofXProg_any encSt_injective encSt_ne_nil)
open Foundations.Glue (decL decL_encodeTuple)

/-! ### The generic table program -/

/-- **The table program** with the cut `n`, the state bound `E`, the answer function `FA` and the
new-state function `FS`. -/
noncomputable def hProgG (n E : ℕ) (FA FS : List Bool → List Bool → List Bool) : XProg (6 + 8) :=
  .seq (glue P1) (.seq (comp 3 4 h34 (cutLook n E (tblOf n E FA) [] []))
    (.seq (comp 5 6 h56 (cutLook n E (tblOf n E FS) [] [])) (glue P2)))

theorem wf_hProgG (n E : ℕ) (FA FS : List Bool → List Bool → List Bool) : (hProgG n E FA FS).WF :=
  ⟨wf_glue (by simp [P1, Prog.WF]), wf_comp (wf_cutLook _ _ _ _ _), wf_comp (wf_cutLook _ _ _ _ _),
    wf_glue (by simp [P2, Prog.WF])⟩

/-- **The law of the table program.** -/
theorem law_hProgG (n E : ℕ) (FA FS : List Bool → List Bool → List Bool) (b y : List Bool)
    (hy : y.length ≤ E) :
    XProg.law (hProgG n E FA FS) (Inline.layout (m := 11) b [] y) =
      PMF.pure (Inline.layout (m := 11) b (cutLookV n E (tblOf n E FA) [] [] b y)
        (if cutLookV n E (tblOf n E FS) [] [] b y = [] then y
          else cutLookV n E (tblOf n E FS) [] [] b y)) := by
  set ansV := cutLookV n E (tblOf n E FA) [] [] b y
  set stV := cutLookV n E (tblOf n E FS) [] [] b y
  have h1 : P1.law ![b, [], y, [], [], [], [], []] = PMF.pure ![b, [], y, b, y, b, y, []] := by
    simp only [P1, Prog.law_seq, Prog.law_prim, PMF.pure_bind, Prim.apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  have hA : XProg.law (cutLook n E (tblOf n E FA) [] [])
      (io2 (R := 6) (![b, [], y, b, y, b, y, []] 3) (![b, [], y, b, y, b, y, []] 4) []) =
      PMF.pure (io2 ansV [] []) := law_cutLook _ _ _ _ _ b y hy
  have hS : XProg.law (cutLook n E (tblOf n E FS) [] [])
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
  rw [layout_eq, hProgG, XProg.law_seq_pure (law_glue_pure h1),
    XProg.law_seq_pure (law_comp_pure 3 4 h34 _ _ ansV hA),
    XProg.law_seq_pure (law_comp_pure 5 6 h56 _ _ stV hS), law_glue_pure h2, layout_eq]

/-- The bound on the answer word of the first lookup. -/
noncomputable def cAG (n E : ℕ) (FA : List Bool → List Bool → List Bool) : ℕ :=
  n + 1 + E + (2 * E + lookCount (tblOf n E FA) [] + ([] : List Bool).length + 12)

/-- The constant part of the time of a lookup. -/
noncomputable def kLookG (n E : ℕ) (tbl : List (List Bool × List Bool)) : ℕ :=
  (n + 2) * (2 * (n + 2) + 5) + 10 * (2 * (n + 11) + 5) +
    (2 * E + lookCount tbl [] + ([] : List Bool).length + 12) *
      (2 * (n + 1 + E + (2 * E + lookCount tbl [] + ([] : List Bool).length + 12)) + 5)

/-- The constant part of the time of the table program. -/
noncomputable def kChG (n E : ℕ) (FA FS : List Bool → List Bool → List Bool) : ℕ :=
  4 * (2 * (E + 4) + 5) + kLookG n E (tblOf n E FA) + kLookG n E (tblOf n E FS) +
    6 * (2 * (E + cAG n E FA + cAG n E FS + 6) + 5)

/-- **The time of the table program.** -/
theorem time_hProgG (n E : ℕ) (FA FS : List Bool → List Bool → List Bool) (B : ℕ) :
    TT (R := 6) (hProgG n E FA FS) (u0 B E) (kChG n E FA FS + 60 * B) := by
  have hP1t : P1.timeBoundT (u0 B E) ≤ 4 * (2 * (B + E + 4) + 5) := by
    have := timeBoundT_le_pcount P1 (by simp [P1, LoopFree]) (u0 B E) (M := B + E) (by
      intro t; fin_cases t <;> simp [u0])
    simpa [P1, pcount] using this
  have hP1l : P1.lenBoundT (u0 B E) = ![B, 0, E, B, E, B, E, 0] := by
    funext j
    fin_cases j <;> simp [P1, Prog.lenBoundT, Prim.lenT, u0, Function.update_apply]
  have hcA := lenBoundT_cutLook n E (tblOf n E FA) [] [] B E
  have hcS := lenBoundT_cutLook n E (tblOf n E FS) [] [] B E
  have htA := timeBoundT_cutLook n E (tblOf n E FA) [] [] B E
  have htS := timeBoundT_cutLook n E (tblOf n E FS) [] [] B E
  set u2 := Function.update (Function.update (![B, 0, E, B, E, B, E, 0] : Fin 8 → ℕ) 4 0) 3
    (cAG n E FA) with hu2
  set u3 := Function.update (Function.update u2 6 0) 5 (cAG n E FS) with hu3
  have hP2t : P2.timeBoundT u3 ≤ 6 * (2 * (B + E + cAG n E FA + cAG n E FS + 6) + 5) := by
    have := timeBoundT_le_pcount P2 (by simp [P2, LoopFree]) u3
      (M := B + E + cAG n E FA + cAG n E FS)
      (by intro t; fin_cases t <;> simp [hu3, hu2, Function.update_apply] <;> omega)
    simpa [P2, pcount] using this
  have h3 : TT (R := 6) (glue P2) u3 (P2.timeBoundT u3) := TT.glue' P2 u3
  have h2 := TT.seq_comp (R := 6) (u := u2) (q := glue P2) 5 6 h56
    (cutLook n E (tblOf n E FS) [] []) (A := B) (B := E) (C := cAG n E FS)
    (by simp [hu2]) (by simp [hu2]) hcS h3
  have h1 := TT.seq_comp (R := 6) (u := ![B, 0, E, B, E, B, E, 0]) 3 4 h34
    (cutLook n E (tblOf n E FA) [] []) (A := B) (B := E) (C := cAG n E FA)
    (by simp) (by simp) hcA h2
  rw [← hP1l] at h1
  have h0 := TT.seq_glue (R := 6) (u := u0 B E) P1 h1
  refine h0.mono ?_
  unfold kChG
  simp only [kLookG, cAG] at *
  omega

/-! ### The joint oracle as tables -/

variable (p : Params) (P : List Bool → List ℕ)

/-- The joint oracle, deterministically. -/
noncomputable def jointFW (o : Fin 2) (b : List Bool) (s : LamportR.St) : List Bool × LamportR.St :=
  if o = 1 then (if b = [] then (s.1, s) else ([], s))
  else if Signature.IsMsg (sigParams p) b ∧ s.2.2.2 = false then
    (simAnsT p P s.2.1 s.2.2.1 b, (s.1, s.2.1, s.2.2.1, true))
  else ([], s)

theorem jointOW_eq (o : Fin 2) (b : List Bool) (s : LamportR.St) :
    jointOW p P (o, b) s = PMF.pure (jointFW p P o b s) := by
  unfold jointOW jointFW
  split_ifs <;> rfl

open Classical in
/-- The state a word encodes (among the states with the invariant). -/
noncomputable def decS (y : List Bool) : Option LamportR.St :=
  if h : ∃ s, InvW p s ∧ LamportR.encSt s = y then some (Classical.choose h) else none

theorem decS_encSt (s : LamportR.St) (hs : InvW p s) : decS p (LamportR.encSt s) = some s := by
  have h : ∃ s', InvW p s' ∧ LamportR.encSt s' = LamportR.encSt s := ⟨s, hs, rfl⟩
  rw [decS, dif_pos h]
  exact congrArg some (encSt_injective (Classical.choose_spec h).2)

/-- The answer of the joint oracle from the state word. -/
noncomputable def ansFW (o : Fin 2) (C y : List Bool) : List Bool :=
  match decS p y with
  | some s => (jointFW p P o C s).1
  | none => []

/-- The new state word of the joint oracle. -/
noncomputable def stFW (o : Fin 2) (C y : List Bool) : List Bool :=
  match decS p y with
  | some s => LamportR.encSt (jointFW p P o C s).2
  | none => []

/-- The cut of the queries of a channel. -/
def cutN (o : Fin 2) : ℕ := if o = 1 then 0 else p.msgLen

/-- **The handler program** of the channel `o`. -/
noncomputable def hProg (o : Fin 2) : XProg (6 + 8) :=
  hProgG (cutN p o) (stLenW p) (ansFW p P o) (stFW p P o)

/-- **The handler program acts as the joint oracle** on the encoded states. -/
theorem law_hProg (o : Fin 2) (b : List Bool) (s : LamportR.St) (hs : InvW p s) :
    XProg.law (hProg p P o) (Inline.layout (m := 11) b [] (LamportR.encSt s)) =
      PMF.pure (Inline.layout (m := 11) b (jointFW p P o b s).1
        (LamportR.encSt (jointFW p P o b s).2)) := by
  have hy := length_encSt_le p s hs
  rw [hProg, law_hProgG _ _ _ _ _ _ hy]
  have hdec := decS_encSt p s hs
  by_cases hb : b.length ≤ cutN p o
  · have hA' : cutLookV (cutN p o) (stLenW p) (tblOf (cutN p o) (stLenW p) (ansFW p P o)) [] [] b
        (LamportR.encSt s) = (jointFW p P o b s).1 := by
      simp only [cutLookV, if_pos hb, List.take_of_length_le hy]
      rw [lookupV_tblOf _ _ _ _ _ _ hb hy, ansFW, hdec]
    have hS' : cutLookV (cutN p o) (stLenW p) (tblOf (cutN p o) (stLenW p) (stFW p P o)) [] [] b
        (LamportR.encSt s) = LamportR.encSt (jointFW p P o b s).2 := by
      simp only [cutLookV, if_pos hb, List.take_of_length_le hy]
      rw [lookupV_tblOf _ _ _ _ _ _ hb hy, stFW, hdec]
    rw [hA', hS', if_neg (encSt_ne_nil _)]
  · have hA' : cutLookV (cutN p o) (stLenW p) (tblOf (cutN p o) (stLenW p) (ansFW p P o)) [] [] b
        (LamportR.encSt s) = [] := by simp only [cutLookV, if_neg hb]
    have hS' : cutLookV (cutN p o) (stLenW p) (tblOf (cutN p o) (stLenW p) (stFW p P o)) [] [] b
        (LamportR.encSt s) = [] := by simp only [cutLookV, if_neg hb]
    have hJ : jointFW p P o b s = ([], s) := by
      unfold jointFW cutN at *
      split_ifs at hb ⊢ with h1 h2 h3
      · exact absurd (by rw [h2]; simp) hb
      · rfl
      · exact absurd (by rw [isMsg_sigParams.1 h3.1]) hb
      · rfl
    rw [hA', hS', if_pos rfl, hJ]

/-- **The constant part of the halting bound.** -/
noncomputable def hq₀ : ℕ :=
  kChG (cutN p 0) (stLenW p) (ansFW p P 0) (stFW p P 0) +
    kChG (cutN p 1) (stLenW p) (ansFW p P 1) (stFW p P 1)

/-- **The handler routines.** -/
noncomputable def HW (o : Fin 2) : Routine (11 + 3) := Routine.ofXProg (hProg p P o) (fun _ => 0)

theorem runs_HW (o : Fin 2) (b : List Bool) (s : LamportR.St) (hs : InvW p s) :
    (HW p P o).RunsIn (hq₀ p P + 60 * b.length) (Inline.layout b [] (LamportR.encSt s))
      ((jointOW p P (o, b) s).map fun r => Inline.layout b r.1 (LamportR.encSt r.2)) := by
  rw [jointOW_eq, PMF.pure_map]
  have hfits : Fits (Inline.layout (m := 11) b [] (LamportR.encSt s))
      (ext8 (R := 6) (u0 b.length (stLenW p)) 0) := by
    rw [layout_eq]
    refine fits_ext8 fun j => ?_
    have := length_encSt_le p s hs
    fin_cases j <;> simp [u0, this]
  have hr := Routine.runs_ofXProg (hProg p P o) (wf_hProgG _ _ _ _) _ _ hfits
  rw [law_hProg p P o b s hs] at hr
  have ht := time_hProgG (cutN p o) (stLenW p) (ansFW p P o) (stFW p P o) b.length
  have hk : kChG (cutN p o) (stLenW p) (ansFW p P o) (stFW p P o) ≤ hq₀ p P := by
    unfold hq₀
    fin_cases o <;> simp
  exact runsIn_ofXProg_any _ _ _ _ _ _
    (Routine.RunsIn.mono ((Routine.runs_iff_runsIn _ _ _).1 hr) (le_trans ht (by omega)))

/-- **The routines handle the joint oracle** for every oracle machine. -/
theorem handlesPW (A : Machine 2) :
    HandlesP A (HW p P) (jointOW p P) LamportR.encSt (InvW p) (hq₀ p P) 60 (ansBoundW p) where
  runs o b s _ hs := runs_HW p P o b s hs
  inv o b s _ hs r hr := inv_jointOW p P o b s hs r hr

end Foundations.WinternitzH
