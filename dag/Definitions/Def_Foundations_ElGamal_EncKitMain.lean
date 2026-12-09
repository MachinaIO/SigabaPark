import Definitions.Def_Foundations_ElGamal_EncKit

/-!
# The handler kit of the closed ElGamal challenger: routines, laws and bounds

The routines of `ElGamalR.EncHandlerKit` built from the local programs of
`Def_Foundations_ElGamal_EncKit` and the generic phases of `Def_Foundations_MachineRoutine`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.ElGamalE

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.ElGamalM Foundations.MRoutine Foundations.TidyRun

/-! ### The global tapes

`23 + 2K + 3` tapes: `0` query, `1` answer, `2` state, `3` the mark of the prefix phase, the local
tapes `2 … 22` at `4 … 24`, `25` the mark of the machine phase, `26 …` the work tapes of the
cipher's tidy run. -/

/-- The local tapes. -/
def eL (K : ℕ) : Fin 23 ↪ Fin (23 + 2 * K + 3) :=
  ⟨fun j => ⟨if j.val = 0 then 1 else if j.val = 1 then 2 else j.val + 2, by split_ifs <;> omega⟩,
    by
      intro a b h
      simp only [Fin.mk.injEq] at h
      ext
      split_ifs at h <;> omega⟩

/-- The tapes of the prefix phase: output `4` (local `2`), input `0`, mark `3`. -/
def eT (K : ℕ) : Fin 3 ↪ Fin (23 + 2 * K + 3) :=
  ⟨fun j => ⟨if j.val = 0 then 4 else if j.val = 1 then 0 else 3, by split_ifs <;> omega⟩,
    by
      intro a b h
      simp only [Fin.mk.injEq] at h
      ext
      have := a.isLt; have := b.isLt
      split_ifs at h <;> omega⟩

/-- The tapes of the machine phase: input `5` (local `3`), output `6` (local `4`), mark `25`, the
work tapes `26 …`. -/
def eM (K : ℕ) : Fin (K + K + 1 + 2) ↪ Fin (23 + 2 * K + 3) :=
  ⟨fun j => ⟨if j.val < 2 * K then 26 + j.val else if j.val = 2 * K then 6
      else if j.val = 2 * K + 1 then 5 else 25, by have := j.isLt; split_ifs <;> omega⟩,
    by
      intro a b h
      simp only [Fin.mk.injEq] at h
      ext
      have := a.isLt; have := b.isLt
      split_ifs at h <;> omega⟩

theorem eL_val (K : ℕ) (j : Fin 23) :
    (eL K j).val = if j.val = 0 then 1 else if j.val = 1 then 2 else j.val + 2 := rfl

theorem eL_ne_zero (K : ℕ) (j : Fin 23) : eL K j ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [eL_val] at this
  simp at this
  split_ifs at this <;> omega

/-! ### Generic facts -/

theorem denote_frame_prog {k m : ℕ} (e : Fin m ↪ Fin k) (p : Prog m) (hp : p.CoinFree)
    (s : Store k) : XProg.denote (XProg.frame e (XProg.prog p)) s =
      pure (embedF e s (Prog.run p fun j => s (e j))) := by
  simp [XProg.denote, Prog.denote_eq_run_of_coinFree p hp]

theorem decodeArgs_enc (xs : List (List Bool)) :
    decodeArgs xs.length (encodeTuple xs) = some xs := by
  have h : ∃ ys : List (List Bool), ys.length = xs.length ∧ encodeTuple ys = encodeTuple xs :=
    ⟨xs, rfl, rfl⟩
  unfold decodeArgs
  rw [dif_pos h]
  exact congrArg some (encodeTuple_injective (Classical.choose_spec h).2)

theorem eq_of_decodeArgs {n : ℕ} {w : List Bool} {xs : List (List Bool)}
    (h : decodeArgs n w = some xs) : encodeTuple xs = w ∧ xs.length = n := by
  unfold decodeArgs at h
  split_ifs at h with hw
  · cases h
    exact ⟨(Classical.choose_spec hw).2, (Classical.choose_spec hw).1⟩

theorem supp_sample_pure {n : ℕ} {x a : Fin n → List Bool}
    (h : Supp (Op := Empty) (ProbOracleComp.sample (pure x)) a) : a = x := by
  have := supp_sample h
  simpa using this

/-! ### The routine of the answering channel -/

/-- The global input store. -/
def gIn (K : ℕ) (q st : List Bool) : Fin (23 + 2 * K + 3) → List Bool :=
  Inline.layout (m := 23 + 2 * K) q [] st

/-- The per-tape bounds of a program phase: the query, and `n` elsewhere. -/
def ℓq (K : ℕ) (lq n : ℕ) : Fin (23 + 2 * K + 3) → ℕ := fun t => if t = 0 then lq else n

theorem ℓq_eL (K lq n : ℕ) : (fun j => ℓq K lq n (eL K j)) = fun _ => n := by
  funext j; simp [ℓq, eL_ne_zero]

/-- **The program phase on the local tapes.** -/
noncomputable def progPhase (K : ℕ) (p : Prog 23) :
    MultiTapePTM (23 + 2 * K + 3) Bool (XProg.frame (eL K) (XProg.prog p)).State :=
  XProg.compile (XProg.frame (eL K) (XProg.prog p))

theorem sruns_progPhase (K : ℕ) (p : Prog 23) (hl : p.LoopFree) (hc : p.CoinFree) (lq n : ℕ) :
    SRuns (progPhase K p) (Prog.timeBoundT p fun _ => n) (fun s => Fits s (ℓq K lq n))
      fun s => ProbOracleComp.sample (pure (embedF (eL K) s (Prog.run p fun j => s (eL K j)))) := by
  have h := srunsProg (XProg.frame (eL K) (XProg.prog p)) (wf_of_lf p hl) (ℓq K lq n)
  rw [XProg.timeBoundT_frame, XProg.timeBoundT_prog, ℓq_eL] at h
  intro s hs
  dsimp only
  rw [← denote_frame_prog (eL K) p hc s]
  exact h s hs

/-- The local view of a global store. -/
def loc (K : ℕ) (s : Fin (23 + 2 * K + 3) → List Bool) : Store 23 := fun j => s (eL K j)

theorem loc_gIn (K : ℕ) (q st : List Bool) : loc K (gIn K q st) = sIn st [] := by
  funext j
  fin_cases j <;> simp [loc, gIn, Inline.layout, sIn, eL]

theorem embedF_eL_val (K : ℕ) (s : Fin (23 + 2 * K + 3) → List Bool) (g : Store 23)
    (t : Fin (23 + 2 * K + 3)) :
    embedF (eL K) s g t = if h : t.val = 1 then g 0 else if h : t.val = 2 then g 1
      else if h : 4 ≤ t.val ∧ t.val ≤ 24 then g ⟨t.val - 2, by omega⟩ else s t := by
  rcases embedF_cases (eL K) s g t with ⟨hn, he⟩ | ⟨j, rfl, he⟩
  · rw [he]
    have hr : ∀ j, eL K j ≠ t := fun j hj => by
      rw [← hj, partialInv_self] at hn; simp at hn
    split_ifs with h1 h2 h3
    · exact absurd (Fin.ext (by rw [eL_val]; simp [h1])) (hr 0)
    · exact absurd (Fin.ext (by rw [eL_val]; simp [h2])) (hr 1)
    · exact absurd (Fin.ext (by rw [eL_val]; split_ifs <;> simp at * <;> omega)) (hr ⟨t.val - 2, by omega⟩)
    · rfl
  · rw [he]
    have hv := eL_val K j
    split_ifs at hv ⊢ with h1 h2 h3 h4 h5 h6 h7 h8 <;>
      first | (congr 1; ext; simp at *; omega) | (exfalso; simp at *; omega)

/-- A global store whose tapes outside the local ones are those of the layout with the local
output `outCv` is that layout. -/
theorem embedF_outCv (K : ℕ) (s : Fin (23 + 2 * K + 3) → List Bool) (q ans st : List Bool)
    (h0 : s 0 = q) (h3 : ∀ t : Fin (23 + 2 * K + 3), t.val = 3 ∨ 25 ≤ t.val → s t = []) :
    embedF (eL K) s (outCv ans st) = Inline.layout (m := 23 + 2 * K) q ans st := by
  funext t
  rw [embedF_eL_val]
  by_cases ht0 : t.val = 0
  · have : t = 0 := Fin.ext ht0
    subst this; simp [Inline.layout, h0]
  · split_ifs with h1 h2 h4
    · simp [outCv, Inline.layout, h1]
    · simp [outCv, Inline.layout, h2]
    · simp [outCv, Inline.layout]
      split_ifs <;> first | omega | rfl | (subst_vars; simp at *)
    · rw [h3 t (by omega)]
      simp [Inline.layout]
      split_ifs <;> first | omega | rfl | (subst_vars; simp at *)

theorem fits_gIn (K : ℕ) (q st : List Bool) (n : ℕ) (hst : st.length ≤ n) :
    Fits (gIn K q st) (ℓq K q.length n) := by
  intro t
  simp only [gIn, Inline.layout, ℓq]
  by_cases h : t = 0
  · subst h; simp
  · rw [if_neg h]
    have : t.val ≠ 0 := fun h' => h (Fin.ext h')
    split_ifs <;> simp_all

/-- **The routine of the answering channel.** -/
noncomputable def routine1 (K n : ℕ) : Routine (23 + 2 * K + 3) :=
  routineF (progPhase K (prog1 n)) (Prog.timeBoundT (prog1 n) fun _ => n)

theorem runsIn_routine1 (K n : ℕ) (q a : List Bool) (x : Option (List Bool × List Bool))
    (ha : a.length < n) (hst : (ElGamalR.encSt (a, x)).length ≤ n) :
    (routine1 K n).RunsIn (Prog.timeBoundT (prog1 n) fun _ => n)
      (gIn K q (ElGamalR.encSt (a, x)))
      (PMF.pure (Inline.layout (m := 23 + 2 * K) q a (ElGamalR.encSt (a, x)))) := by
  have h := runsIn_of_sruns (progPhase K (prog1 n)) (Prog.timeBoundT (prog1 n) fun _ => n) _
    (sruns_progPhase K (prog1 n) (lf_prog1 n) (cf_prog1 n) q.length n)
    (gIn K q (ElGamalR.encSt (a, x))) (fits_gIn K q _ n hst)
  rw [ProbOracleComp.runWith_sample] at h
  simp only [ProbComp.eval_pure, PMF.pure_map] at h
  have hl : (fun j => gIn K q (ElGamalR.encSt (a, x)) (eL K j)) = sIn (ElGamalR.encSt (a, x)) [] :=
    loc_gIn K q _
  rw [hl, run_prog1 n a x ha, embedF_outCv K _ q a _ (by simp [gIn, Inline.layout])
    (fun t ht => by simp [gIn, Inline.layout]; split_ifs <;> first | rfl | omega | (subst_vars; simp at *))] at h
  exact h

/-! ### The routine of the encryption channel -/

/-- **The routine of the encryption channel**: the prefix of the query, the program before the
cipher, the cipher's encryption machine, the program after it. -/
noncomputable def chan0 (E : Machine) (b : Bool) (n N : ℕ) (tbl : List (List Bool × List Bool))
    (pw : List Bool) :=
  (takePhase (Op := Empty) N (eT E.tapes)).seq ((progPhase E.tapes (progA b n tbl pw)).seq
    ((machPhase E (eM E.tapes)).seq (progPhase E.tapes (progC n))))

/-- Its clock. -/
noncomputable def time0 (E : Machine) (b : Bool) (n N : ℕ) (tbl : List (List Bool × List Bool))
    (pw : List Bool) : ℕ :=
  takeTime N + ((Prog.timeBoundT (progA b n tbl pw) fun _ => n) +
    (machTime E + Prog.timeBoundT (progC n) fun _ => n))

/-- The store after the prefix phase. -/
def gS1 (K N : ℕ) (q st : List Bool) : Fin (23 + 2 * K + 3) → List Bool :=
  Function.update (gIn K q st) (eT K tOut) (q.take (N + 1))

/-- The store after the program before the cipher. -/
def gS2 (K N : ℕ) (b : Bool) (n : ℕ) (tbl : List (List Bool × List Bool)) (pw q st : List Bool) :
    Fin (23 + 2 * K + 3) → List Bool :=
  embedF (eL K) (gS1 K N q st) (Prog.run (progA b n tbl pw) fun j => gS1 K N q st (eL K j))

/-- The store after the program after the cipher, for the cipher's output `w`. -/
def gS4 (K N : ℕ) (b : Bool) (n : ℕ) (tbl : List (List Bool × List Bool)) (pw q st w : List Bool) :
    Fin (23 + 2 * K + 3) → List Bool :=
  let s3 := Function.update (gS2 K N b n tbl pw q st) 6 w
  embedF (eL K) s3 (Prog.run (progC n) fun j => s3 (eL K j))

theorem runsIn_chan0_gen (E : Machine) (b : Bool) (n N : ℕ) (tbl : List (List Bool × List Bool))
    (pw q st : List Bool)
    (hF1 : Fits (gS1 E.tapes N q st) (ℓq E.tapes q.length n))
    (hbl : ∀ j, j ≠ inW E → gS2 E.tapes N b n tbl pw q st (eM E.tapes j) = [])
    (hF3 : ∀ w ∈ (E.run (gS2 E.tapes N b n tbl pw q st 5)).support,
      Fits (Function.update (gS2 E.tapes N b n tbl pw q st) 6 w) (ℓq E.tapes q.length n)) :
    (routineF (chan0 E b n N tbl pw) (time0 E b n N tbl pw)).RunsIn (time0 E b n N tbl pw)
      (gIn E.tapes q st)
      ((E.run (gS2 E.tapes N b n tbl pw q st 5)).map fun w => gS4 E.tapes N b n tbl pw q st w) := by
  set K := E.tapes
  set s0 := gIn K q st
  set s1 := gS1 K N q st
  set s2 := gS2 K N b n tbl pw q st
  have heo : eM K (outW E) = 6 := by
    apply Fin.ext; simp [eM, outW, K]; rw [Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega
  have hei : eM K (inW E) = 5 := by
    apply Fin.ext; simp [eM, inW, K]; rw [Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega
  have h4 := (sruns_progPhase K (progC n) (lf_progC n) (cf_progC n) q.length n).mono le_rfl
    (P' := fun s => ∃ w ∈ (E.run (s2 5)).support, s = Function.update s2 6 w)
    (fun s ⟨w, hw, hs⟩ => hs ▸ hF3 w hw)
  have h3 := (srunsMach E (eM K)).mono le_rfl (P' := fun s => s = s2)
    (fun s hs => hs ▸ hbl)
  have h34 := h3.seq h4 (fun s hs a ha => by
    subst hs
    have := supp_sample ha
    rw [ProbComp.eval_map] at this
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp this
    exact ⟨w, by rw [hei] at hw; exact hw, by rw [heo]⟩)
  have h2 := (sruns_progPhase K (progA b n tbl pw) (lf_progA b n tbl pw) (cf_progA b n tbl pw)
    q.length n).mono le_rfl (P' := fun s => s = s1) (fun s hs => hs ▸ hF1)
  have h234 := h2.seq h34 (fun s hs a ha => by
    subst hs
    exact supp_sample_pure ha)
  have h1 := (srunsTake (Op := Empty) N (eT K)).mono le_rfl (P' := fun s => s = s0)
    (fun s hs => by subst hs; constructor <;> simp [s0, gIn, Inline.layout, eT, tOut])
  have h1234 := h1.seq h234 (fun s hs a ha => by
    subst hs
    rw [supp_pure ha]
    simp [s1, gS1, s0, eT, tIn, gIn, Inline.layout])
  have hR := runsIn_of_sruns _ (time0 E b n N tbl pw) _ h1234 s0 rfl
  rw [heo, hei] at hR
  convert hR using 1
  all_goals try rfl
  have h01 : Function.update s0 ((eT K) tOut) (List.take (N + 1) (s0 ((eT K) tIn))) = s1 := by
    simp [s1, gS1, s0, eT, tIn, gIn, Inline.layout]
  simp only [pure_bind, h01, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, ProbComp.eval_map, PMF.map_bind,
    PMF.bind_map, PMF.map_comp]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext w
  simp only [Function.comp_apply, PMF.pure_map]
  rfl

/-! ### The stores of the encryption channel -/

theorem v0 (K : ℕ) : ((0 : Fin (23 + 2 * K + 3)) : ℕ) = 0 := rfl
theorem v3 (K : ℕ) : ((3 : Fin (23 + 2 * K + 3)) : ℕ) = 3 := by
  show 3 % (23 + 2 * K + 3) = 3
  exact Nat.mod_eq_of_lt (by omega)
theorem v4 (K : ℕ) : ((4 : Fin (23 + 2 * K + 3)) : ℕ) = 4 := by
  show 4 % (23 + 2 * K + 3) = 4
  exact Nat.mod_eq_of_lt (by omega)
theorem v5 (K : ℕ) : ((5 : Fin (23 + 2 * K + 3)) : ℕ) = 5 := by
  show 5 % (23 + 2 * K + 3) = 5
  exact Nat.mod_eq_of_lt (by omega)
theorem v6 (K : ℕ) : ((6 : Fin (23 + 2 * K + 3)) : ℕ) = 6 := by
  show 6 % (23 + 2 * K + 3) = 6
  exact Nat.mod_eq_of_lt (by omega)

theorem six_ne_zero (K : ℕ) : (6 : Fin (23 + 2 * K + 3)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; rw [v6, v0] at this; omega

theorem zero_ne_four (K : ℕ) : (0 : Fin (23 + 2 * K + 3)) ≠ 4 := by
  intro h; have := congrArg Fin.val h; rw [v4, v0] at this; omega

theorem eT_out (K : ℕ) : eT K tOut = 4 := Fin.ext (by rw [v4]; rfl)
theorem eT_in (K : ℕ) : eT K tIn = 0 := Fin.ext rfl
theorem eL4 (K : ℕ) : eL K 4 = 6 := Fin.ext (by rw [v6]; rfl)

theorem loc_gS1 (K N : ℕ) (q st : List Bool) :
    (fun j => gS1 K N q st (eL K j)) = sIn st (q.take (N + 1)) := by
  funext j
  simp only [gS1, eT_out]
  by_cases hj : j = 2
  · subst hj
    rw [show eL K 2 = 4 from Fin.ext (by rw [v4]; rfl)]
    simp [sIn]
  · rw [Function.update_of_ne (fun h => hj (by
      have := congrArg Fin.val h; rw [v4, eL_val] at this; ext; simp at this ⊢
      split_ifs at this <;> omega))]
    fin_cases j <;> simp [gIn, Inline.layout, sIn, eL] at hj ⊢

theorem loc_upd (K : ℕ) (s1 : Fin (23 + 2 * K + 3) → List Bool) (g : Store 23) (w : List Bool) :
    (fun j => Function.update (embedF (eL K) s1 g) 6 w (eL K j)) = Function.update g 4 w := by
  funext j
  by_cases hj : j = 4
  · subst hj
    rw [eL4]
    simp
  · rw [Function.update_of_ne hj, Function.update_of_ne, embedF_apply_self]
    rw [← eL4]
    exact fun h => hj ((eL K).injective h)

theorem fits_embed (K n lq : ℕ) (s1 : Fin (23 + 2 * K + 3) → List Bool) (g : Store 23)
    (h1 : Fits s1 (ℓq K lq n)) (hg : ∀ j, (g j).length ≤ n) :
    Fits (embedF (eL K) s1 g) (ℓq K lq n) := by
  intro t
  rcases embedF_cases (eL K) s1 g t with ⟨-, he⟩ | ⟨j, rfl, he⟩
  · rw [he]; exact h1 t
  · rw [he]; simp [ℓq, eL_ne_zero, hg j]

theorem fits_update6 (K n lq : ℕ) (s : Fin (23 + 2 * K + 3) → List Bool) (w : List Bool)
    (h : Fits s (ℓq K lq n)) (hw : w.length ≤ n) : Fits (Function.update s 6 w) (ℓq K lq n) := by
  intro t
  by_cases ht : t = 6
  · subst ht; simp [ℓq, hw, six_ne_zero]
  · rw [Function.update_of_ne ht]; exact h t

theorem fits_gS1 (K N n : ℕ) (q st : List Bool) (hst : st.length ≤ n) (hN : N + 1 ≤ n) :
    Fits (gS1 K N q st) (ℓq K q.length n) := by
  intro t
  simp only [gS1, eT_out]
  by_cases ht : t = 4
  · subst ht
    have : (4 : Fin (23 + 2 * K + 3)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; rw [v4, v0] at this; omega
    simp [ℓq, this]; omega
  · rw [Function.update_of_ne ht]
    exact fits_gIn K q st n hst t

theorem gS1_out (K N : ℕ) (q st : List Bool) (t : Fin (23 + 2 * K + 3))
    (ht : t.val = 3 ∨ 25 ≤ t.val) : gS1 K N q st t = [] := by
  simp only [gS1, eT_out]
  rw [Function.update_of_ne (by intro h; subst h; rw [v4] at ht; omega)]
  simp only [gIn, Inline.layout]
  split_ifs <;> first | rfl | omega

theorem gS1_zero (K N : ℕ) (q st : List Bool) : gS1 K N q st 0 = q := by
  simp only [gS1, eT_out]
  rw [Function.update_of_ne (zero_ne_four K)]
  simp [gIn, Inline.layout]

theorem blank_embed (E : Machine) (s1 : Fin (23 + 2 * E.tapes + 3) → List Bool) (g : Store 23)
    (h1 : ∀ t : Fin (23 + 2 * E.tapes + 3), 25 ≤ t.val → s1 t = []) (h4 : g 4 = []) :
    ∀ j, j ≠ inW E → embedF (eL E.tapes) s1 g (eM E.tapes j) = [] := by
  intro j hj
  have hjv : j.val ≠ 2 * E.tapes + 1 := fun h' => hj (Fin.ext (by simp [inW]; omega))
  have hjl := j.isLt
  simp only [mTapes] at hjl
  have hv : (eM E.tapes j).val = if j.val < 2 * E.tapes then 26 + j.val
      else if j.val = 2 * E.tapes then 6 else if j.val = 2 * E.tapes + 1 then 5 else 25 := rfl
  by_cases h6 : j.val = 2 * E.tapes
  · have : eM E.tapes j = eL E.tapes 4 := by
      rw [eL4]; apply Fin.ext; rw [hv, v6]; simp [h6]
    rw [this, embedF_apply_self]; exact h4
  · rcases embedF_cases (eL E.tapes) s1 g (eM E.tapes j) with ⟨-, he⟩ | ⟨i, hi, -⟩
    · rw [he]; apply h1; rw [hv]; split_ifs <;> omega
    · exfalso
      have hh := congrArg Fin.val hi
      rw [hv, eL_val] at hh
      have hi' := i.isLt
      split_ifs at hh <;> omega

theorem gS4_eq (K : ℕ) (s1 : Fin (23 + 2 * K + 3) → List Bool) (g : Store 23) (w : List Bool)
    (n : ℕ) (q ans st : List Bool) (h0 : s1 0 = q)
    (h3 : ∀ t : Fin (23 + 2 * K + 3), t.val = 3 ∨ 25 ≤ t.val → s1 t = [])
    (hC : Prog.run (progC n) (Function.update g 4 w) = outCv ans st) :
    (let s3 := Function.update (embedF (eL K) s1 g) 6 w;
      embedF (eL K) s3 (Prog.run (progC n) fun j => s3 (eL K j))) =
      Inline.layout (m := 23 + 2 * K) q ans st := by
  simp only
  rw [loc_upd, hC]
  apply embedF_outCv
  · rw [Function.update_of_ne (Ne.symm (six_ne_zero K))]
    rw [embedF_eL_val]; simp [h0]
  · intro t ht
    rw [Function.update_of_ne (by intro h; subst h; rw [v6] at ht; omega)]
    rw [embedF_eL_val]
    split_ifs <;> first | omega | exact h3 t ht

/-! ### The parameters of the kit -/

section Params

variable (P : DLog.ZpParams) (p : PKE.Params) (secS zLen : ℕ) (h : Impl KDF.sig)
  (e : Impl Cipher.sig)

/-- The cipher's encryption machine. -/
noncomputable def Ek : Machine := e.machine Cipher.Alg.enc

/-- A bound on the message lengths. -/
def Lm : ℕ := (encFinset p.msgLens).length

/-- A bound on the valid queries `encodeTuple [m₀, m₁]`. -/
def NN : ℕ := 4 * Lm p + 2

/-- The framed parameters of the cipher. -/
def pwF : List Bool :=
  MultiTapeTM.frame (Cipher.paramsWord (ElGamal.cipherParams secS zLen p.msgLens))

/-- The bound of the word programs. -/
def nn : ℕ := 2 * NN p + 2 * ElGamalR.EB P p zLen h + 2 * ElGamalR.TE e + (pwF p secS zLen).length + 10

/-- The routines. -/
noncomputable def H (b : Bool) (o : Fin 2) : Routine (23 + 2 * (Ek e).tapes + 3) :=
  if o = 0 then routineF (chan0 (Ek e) b (nn P p secS zLen h e) (NN p) (tblL p.msgLens)
      (pwF p secS zLen)) (time0 (Ek e) b (nn P p secS zLen h e) (NN p) (tblL p.msgLens)
      (pwF p secS zLen))
  else routine1 (Ek e).tapes (nn P p secS zLen h e)

end Params

theorem take_eq_of_le {q C : List Bool} {N : ℕ} (h : q.take (N + 1) = C) (hC : C.length ≤ N) :
    q = C := by
  have : q.length ≤ N := by
    have := congrArg List.length h
    rw [List.length_take] at this
    omega
  rw [← h, List.take_of_length_le (by omega)]

theorem length_pair (m₀ m₁ : List Bool) :
    (MultiTapeTM.frame m₀ ++ MultiTapeTM.frame m₁).length = 2 * m₀.length + 2 * m₁.length + 2 := by
  simp [Prog.length_frame]; ring

theorem encSt_length_le (P : DLog.ZpParams) (p : PKE.Params) (zLen : ℕ) (h : Impl KDF.sig)
    (s : ElGamalR.St) (hs : ElGamalR.InvSt P p zLen h s) :
    (ElGamalR.encSt s).length ≤ ElGamalR.EB P p zLen h := ElGamalR.length_encSt_le P p zLen h s hs

/-- **The encryption channel realizes the closed challenger.** -/
theorem runs0 (P : DLog.ZpParams) (p : PKE.Params) (secS zLen : ℕ) (h : Impl KDF.sig)
    (e : Impl Cipher.sig) (b : Bool) (q : List Bool) (s : ElGamalR.St)
    (hs : ElGamalR.InvSt P p zLen h s) :
    (H P p secS zLen h e b 0).RunsIn
      (time0 (Ek e) b (nn P p secS zLen h e) (NN p) (tblL p.msgLens) (pwF p secS zLen))
      (Inline.layout (m := 23 + 2 * (Ek e).tapes) q [] (ElGamalR.encSt s))
      ((ElGamalR.encOracle p (ElGamal.cipherParams secS zLen p.msgLens) e b (0, q) s).map
        fun r => Inline.layout (m := 23 + 2 * (Ek e).tapes) q r.1 (ElGamalR.encSt r.2)) := by
  set E := Ek e
  set n := nn P p secS zLen h e
  set N := NN p
  set tbl := tblL p.msgLens
  set pw := pwF p secS zLen
  set st := ElGamalR.encSt s
  obtain ⟨a, x⟩ := s
  have hEB := encSt_length_le P p zLen h _ hs
  have hst : st.length ≤ n := by simp only [st, n, nn]; omega
  have hN : N + 1 ≤ n := by simp only [N, n, nn]; omega
  have hNA : a.length < n := by
    have : a.length ≤ ElGamalR.NA P p := hs.1
    have : ElGamalR.NA P p ≤ ElGamalR.EB P p zLen h := by unfold ElGamalR.EB; omega
    simp only [n, nn]; omega
  have hTE : ∀ w ∈ (E.run (gS2 E.tapes N b n tbl pw q st 5)).support, w.length ≤ n := by
    intro w hw
    have := ElGamalM.length_le_time_of_mem E _ w hw
    have : E.time = ElGamalR.TE e := rfl
    simp only [n, nn]; omega
  have hF1 := fits_gS1 E.tapes N n q st hst hN
  have hlocS1 := loc_gS1 E.tapes N q st
  have hout : ∀ t : Fin (23 + 2 * E.tapes + 3), 25 ≤ t.val → gS1 E.tapes N q st t = [] :=
    fun t ht => gS1_out E.tapes N q st t (Or.inr ht)
  have hH : H P p secS zLen h e b 0 = routineF (chan0 E b n N tbl pw) (time0 E b n N tbl pw) := by
    rw [H, if_pos rfl]
  rw [hH]
  by_cases hval : (∃ v k, x = some (v, k)) ∧ ∃ m₀ m₁, q = MultiTapeTM.frame m₀ ++
      MultiTapeTM.frame m₁ ∧ m₀.length ∈ p.msgLens ∧ m₀.length = m₁.length
  · obtain ⟨⟨v, k, rfl⟩, m₀, m₁, hq, hl, hle⟩ := hval
    obtain ⟨hv, hk⟩ := hs.2 v k rfl
    have hm₀ : m₀.length ≤ Lm p := ElGamalM.le_length_encFinset hl
    have hqN : q.length ≤ N := by
      rw [hq, length_pair]; simp only [N, NN]; omega
    have hC : q.take (N + 1) = q := List.take_of_length_le (by omega)
    have hnb : ∀ u : List Bool, u.length ≤ ElGamalR.EB P p zLen h → u.length < n := by
      intro u hu; simp only [n, nn]; omega
    have hEBv : v.length ≤ ElGamalR.EB P p zLen h := by unfold ElGamalR.EB; omega
    have hEBk : k.length ≤ ElGamalR.EB P p zLen h := by unfold ElGamalR.EB; omega
    have hA := run_progA_valid p.msgLens b n pw a v k m₀ m₁ hNA (hnb v hEBv) (hnb k hEBk)
      (by simp only [n, nn, N, NN] at *; omega) (by simp only [n, nn, N, NN] at *; omega) hl hle
    set I := pw ++ MultiTapeTM.frame k ++ MultiTapeTM.frame (if b then m₁ else m₀)
    have hg : Prog.run (progA b n tbl pw) (fun j => gS1 E.tapes N q st (eL E.tapes j)) =
        outAv st I a v := by rw [hlocS1, hC, hq]; exact hA
    have hg2 : gS2 E.tapes N b n tbl pw q st = embedF (eL E.tapes) (gS1 E.tapes N q st)
        (outAv st I a v) := by unfold gS2; rw [hg]
    have h5 : gS2 E.tapes N b n tbl pw q st 5 = I := by
      simp only [gS2, hg]
      rw [show (5 : Fin (23 + 2 * E.tapes + 3)) = eL E.tapes 3 from Fin.ext (by rw [v5]; rfl), embedF_apply_self]
      simp [outAv]
    have hm₁ : m₁.length ≤ Lm p := hle ▸ hm₀
    have hpw : pw.length = (pwF p secS zLen).length := rfl
    have hI : I.length ≤ n := by
      have : (if b then m₁ else m₀).length ≤ Lm p := by cases b <;> simpa
      simp only [I, List.length_append, Prog.length_frame, n, nn, N, NN]
      omega
    have hgl : ∀ j, (outAv st I a v j).length ≤ n := by
      intro j; simp only [outAv]
      split_ifs
      · exact hst
      · exact hI
      · simp; omega
      · omega
      · exact (hnb v hEBv).le
      · simp
    have hR := runsIn_chan0_gen E b n N tbl pw q st hF1
      (by rw [hg2]; exact blank_embed E _ _ hout (by simp [outAv]))
      (fun w hw => by
        rw [hg2]
        exact fits_update6 E.tapes n _ _ w (fits_embed E.tapes n _ _ _ hF1 hgl) (hTE w hw))
    rw [h5] at hR
    convert hR using 1
    all_goals try rfl
    have h4 : ∀ w ∈ (E.run I).support, gS4 E.tapes N b n tbl pw q st w = Inline.layout q
        (MultiTapeTM.frame v ++ MultiTapeTM.frame (StreamCipher.dec1 w)) (MultiTapeTM.frame a) := by
      intro w hw
      have hwn := hTE w (by rw [h5]; exact hw)
      unfold gS4
      rw [hg2]
      exact gS4_eq E.tapes _ _ w n q _ _ (gS1_zero _ _ _ _) (fun t ht => gS1_out _ _ _ _ t ht)
        (run_progC_valid n st I a v w hwn hNA.le (hnb v hEBv).le)
    have hqe : q = encodeTuple [m₀, m₁] := by
      rw [hq, Prog.encodeTuple_cons, Prog.encodeTuple_single]
    have hdec : decodeArgs 2 q = some [m₀, m₁] := by rw [hqe]; exact decodeArgs_enc [m₀, m₁]
    have hmsg : PKE.IsMsg p m₀ ∧ PKE.IsMsg p m₁ ∧ m₀.length = m₁.length :=
      ⟨hl, by show m₁.length ∈ p.msgLens; rw [← hle]; exact hl, hle⟩
    have hor : ElGamalR.encOracle p (ElGamal.cipherParams secS zLen p.msgLens) e b (0, q)
        (a, some (v, k)) = (Cipher.enc (ElGamal.cipherParams secS zLen p.msgLens) e k
          (if b then m₁ else m₀)).map (fun c => (encodeTuple [v, c], (a, none))) := by
      simp only [ElGamalR.encOracle, hdec]
      rw [if_neg (by decide), if_pos hmsg]
    have hI' : encodeTuple [Cipher.paramsWord (ElGamal.cipherParams secS zLen p.msgLens), k,
        if b then m₁ else m₀] = I := by
      simp only [I, pw, pwF, Prog.encodeTuple_cons, Prog.encodeTuple_single, List.append_assoc,
        Prog.encodeTuple_nil, List.append_nil]
    rw [hor, PMF.map_comp]
    show PMF.map _ (out1 e Cipher.Alg.enc _ [k, _]) = _
    rw [Glue.out1_eq_map e Cipher.Alg.enc rfl, PMF.map_comp]
    rw [show (e.machine Cipher.Alg.enc) = E from rfl, show
      (Cipher.paramsWord (ElGamal.cipherParams secS zLen p.msgLens) :: [k, if b then m₁ else m₀]) =
        [Cipher.paramsWord (ElGamal.cipherParams secS zLen p.msgLens), k,
          if b then m₁ else m₀] from rfl, hI']
    rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    simp only [Function.comp_apply, h4 w hw, ElGamalR.encSt, Prog.encodeTuple_cons,
      Prog.encodeTuple_single, Prog.encodeTuple_nil, List.append_nil]
  · have hx : ∀ v k, x = some (v, k) → v.length < n ∧ k.length < n := by
      intro v k hvk
      obtain ⟨hv, hk⟩ := hs.2 v k hvk
      have : v.length ≤ ElGamalR.EB P p zLen h ∧ k.length ≤ ElGamalR.EB P p zLen h := by
        unfold ElGamalR.EB; omega
      simp only [n, nn]; omega
    have hCn : (q.take (N + 1)).length < n := by
      rw [List.length_take]; simp only [n, nn, N] at *; omega
    have hCinv : ¬ ((∃ v k, x = some (v, k)) ∧ ∃ m₀ m₁, q.take (N + 1) = MultiTapeTM.frame m₀ ++
        MultiTapeTM.frame m₁ ∧ m₀.length ∈ p.msgLens ∧ m₀.length = m₁.length) := by
      rintro ⟨hx3, m₀, m₁, hC, hl, hle⟩
      apply hval
      refine ⟨hx3, m₀, m₁, ?_, hl, hle⟩
      have hm₀ : m₀.length ≤ Lm p := ElGamalM.le_length_encFinset hl
      refine take_eq_of_le hC ?_
      rw [length_pair]; simp only [N, NN]; omega
    obtain ⟨V, hV, hA⟩ := run_progA_invalid p.msgLens b n pw a x (q.take (N + 1)) hNA hx hCn hCinv
    have hg : Prog.run (progA b n tbl pw) (fun j => gS1 E.tapes N q st (eL E.tapes j)) =
        outAi st a V := by rw [hlocS1]; exact hA
    have hg2 : gS2 E.tapes N b n tbl pw q st = embedF (eL E.tapes) (gS1 E.tapes N q st)
        (outAi st a V) := by unfold gS2; rw [hg]
    have h5 : gS2 E.tapes N b n tbl pw q st 5 = [] := by
      rw [hg2, show (5 : Fin (23 + 2 * E.tapes + 3)) = eL E.tapes 3 from
        Fin.ext (by rw [v5]; rfl), embedF_apply_self]
      simp [outAi]
    have hgl : ∀ j, (outAi st a V j).length ≤ n := by
      intro j; simp only [outAi]
      split_ifs
      · exact hst
      · omega
      · omega
      · simp
    have hR := runsIn_chan0_gen E b n N tbl pw q st hF1
      (by rw [hg2]; exact blank_embed E _ _ hout (by simp [outAi]))
      (fun w hw => by
        rw [hg2]
        exact fits_update6 E.tapes n _ _ w (fits_embed E.tapes n _ _ _ hF1 hgl) (hTE w hw))
    rw [h5] at hR
    convert hR using 1
    all_goals try rfl
    have h4 : ∀ w ∈ (E.run []).support, gS4 E.tapes N b n tbl pw q st w =
        Inline.layout q [] st := by
      intro w hw
      have hwn := hTE w (by rw [h5]; exact hw)
      unfold gS4
      rw [hg2]
      exact gS4_eq E.tapes _ _ w n q _ _ (gS1_zero _ _ _ _) (fun t ht => gS1_out _ _ _ _ t ht)
        (run_progC_invalid n st a V w hwn)
    have hor : ElGamalR.encOracle p (ElGamal.cipherParams secS zLen p.msgLens) e b (0, q) (a, x) =
        PMF.pure ([], (a, x)) := by
      unfold ElGamalR.encOracle
      rw [if_neg (by simp)]
      rcases x with _ | ⟨v, k⟩
      · rfl
      · simp only
        split
        · next m₀ m₁ hd =>
          by_cases hc : PKE.IsMsg p m₀ ∧ PKE.IsMsg p m₁ ∧ m₀.length = m₁.length
          · exfalso
            apply hval
            refine ⟨⟨v, k, rfl⟩, m₀, m₁, ?_, hc.1, hc.2.2⟩
            rw [← (eq_of_decodeArgs hd).1, Prog.encodeTuple_cons, Prog.encodeTuple_single]
          · rw [if_neg hc]
        · rfl
    rw [hor, PMF.pure_map, ← PMF.bind_pure_comp]
    rw [Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (Inline.layout q [] st))
      (fun w hw => by simp [h4 w hw]), PMF.bind_const]

/-- **The answering channel realizes the closed challenger.** -/
theorem runs1 (P : DLog.ZpParams) (p : PKE.Params) (secS zLen : ℕ) (h : Impl KDF.sig)
    (e : Impl Cipher.sig) (b : Bool) (q : List Bool) (s : ElGamalR.St)
    (hs : ElGamalR.InvSt P p zLen h s) :
    (H P p secS zLen h e b 1).RunsIn (Prog.timeBoundT (prog1 (nn P p secS zLen h e)) fun _ =>
        nn P p secS zLen h e)
      (Inline.layout (m := 23 + 2 * (Ek e).tapes) q [] (ElGamalR.encSt s))
      ((ElGamalR.encOracle p (ElGamal.cipherParams secS zLen p.msgLens) e b (1, q) s).map
        fun r => Inline.layout (m := 23 + 2 * (Ek e).tapes) q r.1 (ElGamalR.encSt r.2)) := by
  obtain ⟨a, x⟩ := s
  have hEB := encSt_length_le P p zLen h _ hs
  have hNA : a.length < nn P p secS zLen h e := by
    have : a.length ≤ ElGamalR.NA P p := hs.1
    have : ElGamalR.NA P p ≤ ElGamalR.EB P p zLen h := by unfold ElGamalR.EB; omega
    unfold nn; omega
  have hst : (ElGamalR.encSt (a, x)).length ≤ nn P p secS zLen h e := by unfold nn; omega
  have hH : H P p secS zLen h e b 1 = routine1 (Ek e).tapes (nn P p secS zLen h e) := by
    rw [H, if_neg (by decide)]
  rw [hH]
  have hor : ElGamalR.encOracle p (ElGamal.cipherParams secS zLen p.msgLens) e b (1, q) (a, x) =
      PMF.pure (a, (a, x)) := by
    unfold ElGamalR.encOracle; rw [if_pos rfl]
  rw [hor, PMF.pure_map]
  exact runsIn_routine1 _ _ q a x hNA hst

/-! ### Sizes -/

theorem length_le_sum_frames : ∀ xs : List (List Bool),
    xs.length ≤ (xs.map fun x => 2 * x.length + 1).sum
  | [] => le_rfl
  | x :: xs => by simp only [List.length_cons, List.map_cons, List.sum_cons]
                  have := length_le_sum_frames xs; omega

theorem card_le_Lm (p : PKE.Params) : p.msgLens.card ≤ Lm p := by
  unfold Lm encFinset
  rw [ElGamalR.length_encodeTuple]
  refine le_trans ?_ (length_le_sum_frames _)
  simp

theorem lookCount_tblL (lens : Finset ℕ) (L : ℕ) (hL : ∀ ℓ ∈ lens, ℓ ≤ L) :
    lookCount (tblL lens) [] ≤ lens.card * (L + 5) + 1 := by
  have := lookCount_le (B := L + 1) (tblL lens) [] (by
    intro x hx
    simp only [tblL, List.mem_map, Finset.mem_toList] at hx
    obtain ⟨ℓ, hℓ, rfl⟩ := hx
    simp; exact hL ℓ hℓ)
  unfold tblL at this ⊢
  simp only [List.length_map, Finset.length_toList] at this
  rw [show L + 5 = L + 1 + 4 by ring]
  exact this

theorem size_frame_prog {k m : ℕ} (e : Fin m ↪ Fin k) (p : Prog m) :
    Fintype.card (XProg.frame e (XProg.prog p)).State = p.size :=
  XProg.card_state _

/-! ### Bounds in the size parameter -/

section Bounds

variable (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
  (e : Impl Cipher.sig)

/-- The size parameter. -/
abbrev XX : ℕ := ElGamal.sizeX P p secK secS zLen t h e

theorem one_le_XX : 1 ≤ XX P p secK secS zLen t h e := by
  unfold XX ElGamal.sizeX; omega

theorem cost_Ek_le : (Ek e).cost ≤ XX P p secK secS zLen t h e := by
  unfold XX ElGamal.sizeX Cipher.cost Machine.cost Ek; omega

theorem TE_le : ElGamalR.TE e ≤ XX P p secK secS zLen t h e := by
  have := cost_Ek_le P p secK secS zLen t h e
  unfold Machine.cost at this; unfold ElGamalR.TE; exact le_trans (by unfold Ek; omega) this

theorem Lm_le : Lm p ≤ XX P p secK secS zLen t h e := by
  unfold XX ElGamal.sizeX Lm; omega

theorem NA_eq : ElGamalR.NA P p = 4 * p.secBits + 4 * Lm p + 2 * P.width + 6 := by
  simp [ElGamalR.NA, PKE.view, PKE.paramsWord, ElGamalR.length_encodeTuple, ElGamalR.length_elt,
    unary, Lm]
  ring

theorem EB_le : ElGamalR.EB P p zLen h ≤ 40 * XX P p secK secS zLen t h e := by
  have hTK : ElGamalR.TK h ≤ KDF.cost h := by unfold ElGamalR.TK KDF.cost; omega
  have := NA_eq P p
  have := Lm_le P p secK secS zLen t h e
  unfold ElGamalR.EB ElGamalR.NK
  unfold XX ElGamal.sizeX at *
  omega

theorem pwF_le : (pwF p secS zLen).length ≤ 20 * XX P p secK secS zLen t h e := by
  have := Lm_le P p secK secS zLen t h e
  simp only [pwF, Prog.length_frame, Cipher.paramsWord, ElGamalR.length_encodeTuple,
    ElGamal.cipherParams, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary,
    List.length_replicate]
  unfold XX ElGamal.sizeX at *
  unfold Lm at this
  omega

theorem NN_le : NN p ≤ 6 * XX P p secK secS zLen t h e := by
  have := Lm_le P p secK secS zLen t h e
  have := one_le_XX P p secK secS zLen t h e
  unfold NN; omega

theorem nn_le : nn P p secS zLen h e ≤ 130 * XX P p secK secS zLen t h e := by
  have := NN_le P p secK secS zLen t h e
  have := EB_le P p secK secS zLen t h e
  have := TE_le P p secK secS zLen t h e
  have := pwF_le P p secK secS zLen t h e
  have := one_le_XX P p secK secS zLen t h e
  unfold nn; omega

/-- The size of every program is at most `c X²`. -/
theorem pcountA_le (b : Bool) :
    pcount (progA b (nn P p secS zLen h e) (tblL p.msgLens) (pwF p secS zLen)) ≤
      8000 * XX P p secK secS zLen t h e ^ 2 := by
  rw [pcount_progA]
  have hX := one_le_XX P p secK secS zLen t h e
  have h1 := nn_le P p secK secS zLen t h e
  have h2 := pwF_le P p secK secS zLen t h e
  have h3 := lookCount_tblL p.msgLens (Lm p) (fun ℓ hℓ => ElGamalM.le_length_encFinset hℓ)
  have h4 := card_le_Lm p
  have h5 := Lm_le P p secK secS zLen t h e
  set X := XX P p secK secS zLen t h e
  have h6 : p.msgLens.card * (Lm p + 5) ≤ X * (X + 5) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem time_le_pc (q : Prog 23) (hl : q.LoopFree) (n : ℕ) :
    Prog.timeBoundT q (fun _ => n) ≤ pcount q * (2 * (n + pcount q) + 5) :=
  timeBoundT_le_pcount q hl _ (fun _ => le_rfl)

theorem machTime_le (E : Machine) : machTime E ≤ 30 * E.cost ^ 2 := by
  have h1 := E.one_le_cost
  have ht : E.time ≤ E.cost := by unfold Machine.cost; omega
  have hk : E.tapes ≤ E.cost := by
    have : E.tapes ≤ E.descLen := by
      unfold Machine.descLen Machine.entryBits
      have : 1 ≤ 3 ^ E.tapes := Nat.one_le_pow _ _ (by norm_num)
      have hs1 : 1 ≤ E.states := Fin.pos E.machine.initial
      simp only [pow_zero, mul_one, mul_zero, add_zero]
      calc E.tapes ≤ 4 + 4 * E.tapes + Nat.size 0 + E.states.size := by omega
        _ ≤ 6 * E.states * 3 ^ E.tapes * (4 + 4 * E.tapes + Nat.size 0 + E.states.size) :=
          Nat.le_mul_of_pos_left _ (by positivity)
    unfold Machine.cost; omega
  unfold machTime tidyTime cleanTime
  have : E.tapes * (5 * E.time + 5) ≤ E.cost * (5 * E.cost + 5) := Nat.mul_le_mul hk (by omega)
  nlinarith

theorem three_pow_tapes_le (E : Machine) : 3 ^ E.tapes ≤ E.cost := by
  have : 3 ^ E.tapes ≤ E.descLen := by
    unfold Machine.descLen
    have hs1 : 1 ≤ E.states := Fin.pos E.machine.initial
    have : 1 ≤ Machine.entryBits E.tapes E.states 0 := by unfold Machine.entryBits; omega
    simp only [pow_zero, mul_one]
    have h6 : 3 ^ E.tapes ≤ 6 * E.states * 3 ^ E.tapes := Nat.le_mul_of_pos_left _ (by omega)
    exact h6.trans (Nat.le_mul_of_pos_right _ this)
  unfold Machine.cost; omega

end Bounds

section Kit

variable (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
  (e : Impl Cipher.sig)

theorem time0_le (b : Bool) :
    time0 (Ek e) b (nn P p secS zLen h e) (NN p) (tblL p.msgLens) (pwF p secS zLen) ≤
      200000000 * XX P p secK secS zLen t h e ^ 4 := by
  have hX := one_le_XX P p secK secS zLen t h e
  have hn := nn_le P p secK secS zLen t h e
  have hN := NN_le P p secK secS zLen t h e
  have hA := pcountA_le P p secK secS zLen t h e b
  have hc := cost_Ek_le P p secK secS zLen t h e
  have tA := time_le_pc _ (lf_progA b (nn P p secS zLen h e) (tblL p.msgLens) (pwF p secS zLen))
    (nn P p secS zLen h e)
  have tC := time_le_pc _ (lf_progC (nn P p secS zLen h e)) (nn P p secS zLen h e)
  have hM := machTime_le (Ek e)
  rw [pcount_progC] at tC
  set X := XX P p secK secS zLen t h e
  set n := nn P p secS zLen h e
  set a := pcount (progA b n (tblL p.msgLens) (pwF p secS zLen))
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX4 : X ^ 2 ≤ X ^ 4 := by nlinarith
  have e1 : a * (2 * (n + a) + 5) ≤ 8000 * X ^ 2 * (2 * (130 * X + 8000 * X ^ 2) + 5) :=
    Nat.mul_le_mul hA (by omega)
  have e2 : (28 * n + 43) * (2 * (n + (28 * n + 43)) + 5) ≤
      (28 * (130 * X) + 43 * X) * (2 * (130 * X + (28 * (130 * X) + 43 * X)) + 5 * X) :=
    Nat.mul_le_mul (by omega) (by nlinarith)
  have e3 : (Ek e).cost ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hc 2
  unfold time0 takeTime
  nlinarith

theorem time1_le :
    Prog.timeBoundT (prog1 (nn P p secS zLen h e)) (fun _ => nn P p secS zLen h e) ≤
      10000000 * XX P p secK secS zLen t h e ^ 4 := by
  have hX := one_le_XX P p secK secS zLen t h e
  have hn := nn_le P p secK secS zLen t h e
  have t1 := time_le_pc _ (lf_prog1 (nn P p secS zLen h e)) (nn P p secS zLen h e)
  rw [pcount_prog1] at t1
  set X := XX P p secK secS zLen t h e
  set n := nn P p secS zLen h e
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX4 : X ^ 2 ≤ X ^ 4 := by nlinarith
  have e2 : (8 * n + 4) * (2 * (n + (8 * n + 4)) + 5) ≤
      (8 * (130 * X) + 4 * X) * (2 * (130 * X + (8 * (130 * X) + 4 * X)) + 5 * X) :=
    Nat.mul_le_mul (by omega) (by nlinarith)
  nlinarith

theorem states_le (b : Bool) (o : Fin 2) :
    (H P p secS zLen h e b o).states ≤ 2000000 * XX P p secK secS zLen t h e ^ 4 := by
  have hX := one_le_XX P p secK secS zLen t h e
  have hn := nn_le P p secK secS zLen t h e
  have hN := NN_le P p secK secS zLen t h e
  have hc := cost_Ek_le P p secK secS zLen t h e
  set X := XX P p secK secS zLen t h e
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX4 : X ^ 2 ≤ X ^ 4 := by nlinarith
  fin_cases o
  · show (H P p secS zLen h e b 0).states ≤ _
    rw [H, if_pos rfl, states_routineF]
    rw [Nat.card_sum, natCard_takePhase, Nat.card_sum, Nat.card_sum, natCard_machPhase,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, size_frame_prog, size_frame_prog]
    have sA := size_le_pcount _ (lf_progA b (nn P p secS zLen h e) (tblL p.msgLens)
      (pwF p secS zLen))
    have sC := size_le_pcount _ (lf_progC (nn P p secS zLen h e))
    have hA := pcountA_le P p secK secS zLen t h e b
    have hm := machStates_le (Ek e)
    have e3 : (Ek e).cost ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hc 2
    rw [pcount_progC] at sC
    nlinarith
  · show (H P p secS zLen h e b 1).states ≤ _
    rw [H, if_neg (by decide), routine1, states_routineF, Nat.card_eq_fintype_card]
    rw [size_frame_prog]
    have s1 := size_le_pcount _ (lf_prog1 (nn P p secS zLen h e))
    rw [pcount_prog1] at s1
    nlinarith

theorem three_pow_m_le :
    3 ^ (23 + 2 * (Ek e).tapes) ≤ 100000000000 * XX P p secK secS zLen t h e ^ 4 := by
  have hX := one_le_XX P p secK secS zLen t h e
  have hc := cost_Ek_le P p secK secS zLen t h e
  have h3 := three_pow_tapes_le (Ek e)
  set X := XX P p secK secS zLen t h e
  have hX4 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  have hk : 3 ^ (Ek e).tapes ≤ X := h3.trans hc
  have hp : 3 ^ (2 * (Ek e).tapes) = (3 ^ (Ek e).tapes) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [pow_add, hp]
  have : (3 ^ (Ek e).tapes) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hk 2
  have : 3 ^ 23 = 94143178827 := by norm_num
  nlinarith

/-- **The handler kit of the closed challenger** with `c = 10¹¹`, `d = 4`. -/
noncomputable def kit : ElGamalR.EncHandlerKit P p secK secS zLen t h e 100000000000 4 where
  m := 23 + 2 * (Ek e).tapes
  H := H P p secS zLen h e
  q₀ := time0 (Ek e) false (nn P p secS zLen h e) (NN p) (tblL p.msgLens) (pwF p secS zLen) +
    time0 (Ek e) true (nn P p secS zLen h e) (NN p) (tblL p.msgLens) (pwF p secS zLen) +
    Prog.timeBoundT (prog1 (nn P p secS zLen h e)) (fun _ => nn P p secS zLen h e)
  q₁ := 0
  runs b o q s hs := by
    fin_cases o
    · refine (runs0 P p secS zLen h e b q s hs).mono ?_
      cases b <;> omega
    · exact (runs1 P p secS zLen h e b q s hs).mono (by omega)
  bound_m := three_pow_m_le P p secK secS zLen t h e
  bound_states b o := (states_le P p secK secS zLen t h e b o).trans
    (Nat.mul_le_mul_right _ (by norm_num))
  bound_q₀ := by
    show _ ≤ 100000000000 * XX P p secK secS zLen t h e ^ 4
    have := time0_le P p secK secS zLen t h e false
    have := time0_le P p secK secS zLen t h e true
    have := time1_le P p secK secS zLen t h e
    omega
  bound_q₁ := Nat.zero_le _

end Kit

/-- **`Foundations.ElGamalR.encHandlerKit_exists`.** -/
theorem encHandlerKit_exists' :
    ∃ c d : ℕ, ∀ (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ)
      (h : Impl KDF.sig) (e : Impl Cipher.sig), P.Valid →
      Nonempty (ElGamalR.EncHandlerKit P p secK secS zLen t h e c d) :=
  ⟨100000000000, 4, fun P p secK secS zLen t h e _ => ⟨kit P p secK secS zLen t h e⟩⟩

end Foundations.ElGamalE
