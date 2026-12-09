import Definitions.Def_Foundations_Impl_PRFMAC
import Definitions.Def_Foundations_InlineRelay

open SigabaNeo Foundations

namespace Foundations.PRFMAC.RelayRed

open Cslib Turing Foundations.Relay

/-! ### The relay specification of the book's `B`

`n` bits of message, `L` bits of tag. The monitor records each query buffer while it has at most
`n` bits (`recStep`), collects the queried words of exactly `n` bits (`Hs`), and parses the output
`encodeTuple [m, t]` with `|m| ≤ n`, `|t| ≤ L` (`Ou`). The finisher queries `m` and compares the
answer with `t` when `|m| = n` and `m` was not queried. -/

/-- The parser's states: phase (`0`: in the frame of `m`, `1`: in that of `t`, `2`: done), `m`
and `t` so far, and whether the next bit is a data bit. -/
abbrev OuS (n L : ℕ) : Type := Option (Fin 3 × WordLe n × WordLe L × Bool)

instance (n L : ℕ) : DecidableEq (OuS n L) := @Option.instDecidableEq _ inferInstance

noncomputable instance (n L : ℕ) : Fintype (OuS n L) := @instFintypeOption _ inferInstance

/-- A step of the parser of `encodeTuple [m, t]`. -/
def ouStep (n L : ℕ) : OuS n L → Bool → OuS n L
  | none, _ => none
  | some (p, m, t, f), b =>
    if p.val = 0 then
      if f then (if h : m.1.length < n then some (0, ⟨m.1 ++ [b], by simp; omega⟩, t, false)
        else none)
      else if b then some (0, m, t, true) else some (1, m, t, false)
    else if p.val = 1 then
      if f then (if h : t.1.length < L then some (1, m, ⟨t.1 ++ [b], by simp; omega⟩, false)
        else none)
      else if b then some (1, m, t, true) else some (2, m, t, false)
    else none

/-- The start of the parser. -/
def ou0 (n L : ℕ) : OuS n L := some (0, ⟨[], by simp⟩, ⟨[], by simp⟩, false)

/-- A step of the history automaton: collect the queried words of exactly `n` bits. -/
def hsStep (n : ℕ) (_ : Fin 1) (b : Option (WordLe n)) (H : Finset (WordLe n)) :
    Finset (WordLe n) :=
  match b with
  | some w => if w.1.length = n then insert w H else H
  | none => H

/-- The finisher's query: `m` once the parse is done. -/
def qWord (n L : ℕ) (μ : OuS n L × Finset (WordLe n)) : List Bool :=
  match μ.1 with
  | some (p, m, _, _) => if p.val = 2 then m.1 else []
  | none => []

theorem qWord_le (n L : ℕ) (μ : OuS n L × Finset (WordLe n)) : (qWord n L μ).length ≤ n := by
  unfold qWord
  rcases μ.1 with _ | ⟨p, m, t, f⟩
  · simp
  · dsimp only; split_ifs
    · exact m.2
    · simp

/-- The answer automaton's start: compare with `t` when the parse is done, `|m| = n` and `m` was
not queried; otherwise reject. -/
def anInit (n L : ℕ) (μ : OuS n L × Finset (WordLe n)) : Option (WordLe L × WordLe L) :=
  match μ.1 with
  | some (p, m, t, _) => if p.val = 2 ∧ m.1.length = n ∧ m ∉ μ.2 then some (t, ⟨[], by simp⟩)
      else none
  | none => none

/-- A step of the answer automaton: record the answer while it has at most `L` bits. -/
def anStep (L : ℕ) : Option (WordLe L × WordLe L) → Bool → Option (WordLe L × WordLe L)
  | some (t, a), b => if h : a.1.length < L then some (t, ⟨a.1 ++ [b], by simp; omega⟩) else none
  | none, _ => none

/-- The output: `[true]` iff the answer is `t`. -/
def oWord (L : ℕ) : Option (WordLe L × WordLe L) → List Bool
  | some (t, a) => [decide (a = t)]
  | none => [false]

theorem oWord_le (L : ℕ) (a : Option (WordLe L × WordLe L)) : (oWord L a).length ≤ 1 := by
  rcases a with _ | ⟨t, a⟩ <;> simp [oWord]

/-- **The relay specification of the book's `B`.** -/
noncomputable def spec (n L : ℕ) : Spec 1 where
  Bf := Option (WordLe n)
  bf0 := some ⟨[], by simp⟩
  bfStep := recStep n
  Ou := OuS n L
  ou0 := ou0 n L
  ouStep := ouStep n L
  Hs := Finset (WordLe n)
  hs0 := ∅
  hsStep := hsStep n
  ch := 0
  qLen := n
  qWord := qWord n L
  qWord_le := qWord_le n L
  An := Option (WordLe L × WordLe L)
  anInit := anInit n L
  anStep := anStep L
  oLen := 1
  oWord := oWord L
  oWord_le := oWord_le L


/-! ### The parser -/

/-- The pairs `[true, b]` of a frame's data. -/
def pairs (u : List Bool) : List Bool := u.flatMap fun b => [true, b]

theorem frame_eq (u : List Bool) : MultiTapeTM.frame u = pairs u ++ [false] := rfl

theorem pairs_append (u v : List Bool) : pairs (u ++ v) = pairs u ++ pairs v := by
  simp [pairs, List.flatMap_append]

/-- The word read to reach a parser state. -/
def repr (n L : ℕ) (st : Fin 3 × WordLe n × WordLe L × Bool) : List Bool :=
  if st.1.val = 0 then pairs st.2.1.1 ++ (if st.2.2.2 then [true] else [])
  else if st.1.val = 1 then MultiTapeTM.frame st.2.1.1 ++ pairs st.2.2.1.1 ++
    (if st.2.2.2 then [true] else [])
  else MultiTapeTM.frame st.2.1.1 ++ MultiTapeTM.frame st.2.2.1.1

/-- The invariant of the reachable parser states. -/
def Inv (n L : ℕ) (st : Fin 3 × WordLe n × WordLe L × Bool) : Prop :=
  (st.1.val = 0 → st.2.2.1.1 = []) ∧ (st.1.val = 2 → st.2.2.2 = false)

/-- **Soundness of the parser**: a reachable state is reached exactly by its word. -/
theorem parse_sound (n L : ℕ) (w : List Bool) :
    ∀ st, w.foldl (ouStep n L) (ou0 n L) = some st → w = repr n L st ∧ Inv n L st := by
  induction w using List.reverseRecOn with
  | nil =>
    intro st h
    simp only [List.foldl_nil, ou0, Option.some.injEq] at h
    subst h
    refine ⟨by simp [repr, pairs], by simp [Inv], by simp [Inv]⟩
  | append_singleton w b ih =>
    intro st h
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    rcases hw : w.foldl (ouStep n L) (ou0 n L) with _ | ⟨p, m, t, f⟩
    · rw [hw] at h; simp [ouStep] at h
    · rw [hw] at h
      obtain ⟨hrep, hinv0, hinv2⟩ := ih _ hw
      have hp : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 := by omega
      rcases hp with hp | hp | hp
      · have ht : t.1 = [] := hinv0 hp
        rcases f with _ | _ <;> rcases b with _ | _
        · simp only [ouStep, hp, ite_true, Bool.false_eq_true, ite_false,
            Option.some.injEq] at h
          subst h
          refine ⟨?_, by simp [Inv], by simp [Inv]⟩
          rw [hrep]
          simp [repr, hp, ht, frame_eq, pairs]
        · simp only [ouStep, hp, ite_true, Bool.false_eq_true, ite_false,
            Option.some.injEq] at h
          subst h
          refine ⟨?_, by simp [Inv, ht], by simp [Inv]⟩
          rw [hrep]
          simp [repr, hp]
        · simp only [ouStep, hp, ite_true] at h
          split_ifs at h with hl
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨?_, by simp [Inv, ht], by simp [Inv]⟩
          rw [hrep]
          simp [repr, hp, pairs_append, pairs]
        · simp only [ouStep, hp, ite_true] at h
          split_ifs at h with hl
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨?_, by simp [Inv, ht], by simp [Inv]⟩
          rw [hrep]
          simp [repr, hp, pairs_append, pairs]
      · have hp0 : ¬ p.val = 0 := by omega
        rcases f with _ | _ <;> rcases b with _ | _
        · simp only [ouStep, hp, one_ne_zero, if_false, ite_true, ite_false, Bool.false_eq_true,
            Option.some.injEq] at h
          subst h
          refine ⟨?_, by simp [Inv], by simp [Inv]⟩
          rw [hrep]
          simp [repr, hp, hp0, frame_eq]
        · simp only [ouStep, hp, one_ne_zero, if_false, ite_true, ite_false, Bool.false_eq_true,
            Option.some.injEq] at h
          subst h
          refine ⟨?_, by simp [Inv], by simp [Inv]⟩
          rw [hrep]
          simp [repr, hp, hp0]
        · simp only [ouStep, hp, one_ne_zero, if_false, ite_true, ite_false] at h
          split_ifs at h with hl
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨?_, by simp [Inv], by simp [Inv]⟩
          rw [hrep]
          simp [repr, hp, hp0, pairs_append, pairs]
        · simp only [ouStep, hp, one_ne_zero, if_false, ite_true, ite_false] at h
          split_ifs at h with hl
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨?_, by simp [Inv], by simp [Inv]⟩
          rw [hrep]
          simp [repr, hp, hp0, pairs_append, pairs]
      · have hp0 : ¬ p.val = 0 := by omega
        have hp1 : ¬ p.val = 1 := by omega
        simp [ouStep, hp0, hp1] at h

theorem step0_mark (n L : ℕ) (m : WordLe n) (t : WordLe L) :
    ouStep n L (some (0, m, t, false)) true = some (0, m, t, true) := rfl

theorem step0_end (n L : ℕ) (m : WordLe n) (t : WordLe L) :
    ouStep n L (some (0, m, t, false)) false = some (1, m, t, false) := rfl

theorem step0_data (n L : ℕ) (m : WordLe n) (t : WordLe L) (b : Bool) (h : m.1.length < n) :
    ouStep n L (some (0, m, t, true)) b = some (0, ⟨m.1 ++ [b], by simp; omega⟩, t, false) := by
  simp only [ouStep]
  rw [dif_pos h]
  rfl

theorem step1_mark (n L : ℕ) (m : WordLe n) (t : WordLe L) :
    ouStep n L (some (1, m, t, false)) true = some (1, m, t, true) := rfl

theorem step1_end (n L : ℕ) (m : WordLe n) (t : WordLe L) :
    ouStep n L (some (1, m, t, false)) false = some (2, m, t, false) := rfl

theorem step1_data (n L : ℕ) (m : WordLe n) (t : WordLe L) (b : Bool) (h : t.1.length < L) :
    ouStep n L (some (1, m, t, true)) b = some (1, m, ⟨t.1 ++ [b], by simp; omega⟩, false) := by
  simp only [ouStep]
  rw [dif_pos h]
  rfl

/-- Reading the pairs of `u` in the frame of `m`. -/
theorem parse_pairs0 (n L : ℕ) (t : WordLe L) :
    ∀ (u : List Bool) (m : WordLe n) (hm : m.1.length + u.length ≤ n),
      (pairs u).foldl (ouStep n L) (some (0, m, t, false)) =
        some (0, ⟨m.1 ++ u, by simp; omega⟩, t, false) := by
  intro u
  induction u with
  | nil => intro m hm; simp [pairs]
  | cons b u ih =>
    intro m hm
    simp only [pairs, List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
    have hl : m.1.length < n := by simp at hm; omega
    rw [step0_mark, step0_data n L m t b hl]
    have := ih ⟨m.1 ++ [b], by simp; omega⟩ (by simp at hm ⊢; omega)
    simp only [pairs] at this
    rw [this]
    simp

/-- Reading the pairs of `u` in the frame of `t`. -/
theorem parse_pairs1 (n L : ℕ) (m : WordLe n) :
    ∀ (u : List Bool) (t : WordLe L) (ht : t.1.length + u.length ≤ L),
      (pairs u).foldl (ouStep n L) (some (1, m, t, false)) =
        some (1, m, ⟨t.1 ++ u, by simp; omega⟩, false) := by
  intro u
  induction u with
  | nil => intro t ht; simp [pairs]
  | cons b u ih =>
    intro t ht
    simp only [pairs, List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
    have hl : t.1.length < L := by simp at ht; omega
    rw [step1_mark, step1_data n L m t b hl]
    have := ih ⟨t.1 ++ [b], by simp; omega⟩ (by simp at ht ⊢; omega)
    simp only [pairs] at this
    rw [this]
    simp

theorem encodeTuple_two (m t : List Bool) :
    encodeTuple [m, t] = MultiTapeTM.frame m ++ MultiTapeTM.frame t := by
  show MultiTapeTM.frame m ++ (MultiTapeTM.frame t ++ []) = _
  rw [List.append_nil]

/-- **Completeness of the parser.** -/
theorem parse_complete (n L : ℕ) (m t : List Bool) (hm : m.length ≤ n) (ht : t.length ≤ L) :
    (encodeTuple [m, t]).foldl (ouStep n L) (ou0 n L) =
      some (2, ⟨m, hm⟩, ⟨t, ht⟩, false) := by
  rw [encodeTuple_two, frame_eq, frame_eq]
  simp only [List.foldl_append, ou0]
  rw [parse_pairs0 n L _ m ⟨[], by simp⟩ (by simpa using hm)]
  simp only [List.nil_append, List.foldl_cons, List.foldl_nil]
  rw [step0_end, parse_pairs1 n L _ t ⟨[], by simp⟩ (by simpa using ht)]
  simp only [List.nil_append, List.foldl_cons, List.foldl_nil]
  rw [step1_end]

theorem decodeArgs_encodeTuple (xs : List (List Bool)) :
    decodeArgs xs.length (encodeTuple xs) = some xs := by
  have h : ∃ ys : List (List Bool), ys.length = xs.length ∧ encodeTuple ys = encodeTuple xs :=
    ⟨xs, rfl, rfl⟩
  unfold decodeArgs
  rw [dite_eq_left h]
  exact congrArg some (encodeTuple_injective (Classical.choose_spec h).2)

theorem decodeArgs_two {w : List Bool} {xs : List (List Bool)} (h : decodeArgs 2 w = some xs) :
    ∃ m t, xs = [m, t] ∧ w = encodeTuple [m, t] := by
  unfold decodeArgs at h
  split_ifs at h with hex
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨hl, he⟩ := Classical.choose_spec hex
  match hc : Classical.choose hex, hl with
  | [m, t], _ => exact ⟨m, t, rfl, by rw [← he, hc]⟩

/-! ### The history and answer automata -/

/-- The collected queries. -/
def hsF (n : ℕ) (h : List (Fin 1 × List Bool)) : Finset (WordLe n) :=
  h.foldl (fun H q => hsStep n q.1 (q.2.foldl (recStep n) (some ⟨[], by simp⟩)) H) ∅

theorem hsRun_eq (n L : ℕ) (h : List (Fin 1 × List Bool)) : (spec n L).hsRun h = hsF n h := rfl

theorem mem_hsStep (n : ℕ) (q : Fin 1 × List Bool) (H : Finset (WordLe n)) (m : WordLe n) :
    m ∈ hsStep n q.1 (q.2.foldl (recStep n) (some ⟨[], by simp⟩)) H ↔
      m ∈ H ∨ (m.1.length = n ∧ m.1 = q.2) := by
  rw [recRun]
  by_cases hq : q.2.length ≤ n
  · rw [dif_pos hq]
    simp only [hsStep]
    by_cases hqn : q.2.length = n
    · rw [if_pos hqn, Finset.mem_insert, Subtype.ext_iff]
      constructor
      · rintro (he | he)
        · exact Or.inr ⟨by rw [he]; exact hqn, he⟩
        · exact Or.inl he
      · rintro (he | ⟨_, he⟩)
        · exact Or.inr he
        · exact Or.inl he
    · rw [if_neg hqn]
      constructor
      · exact Or.inl
      · rintro (he | ⟨hl, he⟩)
        · exact he
        · exact absurd (he ▸ hl) hqn
  · rw [dif_neg hq]
    simp only [hsStep]
    constructor
    · exact Or.inl
    · rintro (he | ⟨hl, he⟩)
      · exact he
      · exact absurd (he ▸ hl.le) hq

theorem mem_hsF (n : ℕ) (h : List (Fin 1 × List Bool)) (m : WordLe n) :
    m ∈ hsF n h ↔ m.1.length = n ∧ m.1 ∈ h.map Prod.snd := by
  have key : ∀ (h : List (Fin 1 × List Bool)) (H : Finset (WordLe n)),
      m ∈ h.foldl (fun H q => hsStep n q.1 (q.2.foldl (recStep n) (some ⟨[], by simp⟩)) H) H ↔
        m ∈ H ∨ (m.1.length = n ∧ m.1 ∈ h.map Prod.snd) := by
    intro h
    induction h with
    | nil => intro H; simp
    | cons q h ih =>
      intro H
      rw [List.foldl_cons, ih, mem_hsStep, List.map_cons, List.mem_cons]
      tauto
  unfold hsF
  rw [key]
  simp

theorem anRun_none (L : ℕ) (a : List Bool) :
    a.foldl (anStep L) none = none := by
  induction a with
  | nil => rfl
  | cons b a ih => simpa [anStep] using ih

theorem anRun_some (L : ℕ) (t : WordLe L) (a : List Bool) :
    a.foldl (anStep L) (some (t, ⟨[], by simp⟩)) =
      if h : a.length ≤ L then some (t, ⟨a, h⟩) else none := by
  induction a using List.reverseRecOn with
  | nil => simp
  | append_singleton a b ih =>
    rw [List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    by_cases h : a.length ≤ L
    · rw [dif_pos h]
      simp only [anStep]
      by_cases h' : a.length < L
      · rw [dif_pos h', dif_pos (by omega)]
      · rw [dif_neg h', dif_neg (by omega)]
    · rw [dif_neg h, dif_neg (by omega)]
      rfl


/-! ### The verdicts of the game and of the relay machine -/

section Verdict

variable {n L : ℕ} {g : List Bool → PMF (List Bool)} (hg : DetFun n L g)
include hg

/-- The value of the deterministic function `g` (and `[]` off `{0,1}^n`). -/
noncomputable def gv (q : List Bool) : List Bool :=
  if h : q.length = n then Classical.choose (hg q h) else []

theorem g_eq (q : List Bool) (h : q.length = n) : g q = PMF.pure (gv hg q) := by
  unfold gv; rw [dif_pos h]; exact (Classical.choose_spec (hg q h)).2

theorem gv_length (q : List Bool) (h : q.length = n) : (gv hg q).length = L := by
  unfold gv; rw [dif_pos h]; exact (Classical.choose_spec (hg q h)).1

theorem gv_off (q : List Bool) (h : ¬ q.length = n) : gv hg q = [] := by
  unfold gv; rw [dif_neg h]

theorem evalOracle_eq (q : Fin 1 × List Bool) (s : Unit) :
    PRF.evalOracle n g q s = PMF.pure (gv hg q.2, s) := by
  unfold PRF.evalOracle
  by_cases h : q.2.length = n
  · rw [if_pos h, g_eq hg _ h, PMF.pure_map]
  · rw [if_neg h, gv_off hg _ h]

/-- The signed pairs of a history of queries. -/
noncomputable def signedOf (h : List (Fin 1 × List Bool)) : List (List Bool × List Bool) :=
  h.filterMap fun q => if q.2.length = n then some (q.2, gv hg q.2) else none

theorem mem_signedOf (h : List (Fin 1 × List Bool)) (m t : List Bool) :
    (m, t) ∈ signedOf hg h ↔ m.length = n ∧ m ∈ h.map Prod.snd ∧ t = gv hg m := by
  unfold signedOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨q, hq, he⟩
    split_ifs at he with hl
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hl, List.mem_map_of_mem hq, rfl⟩
  · rintro ⟨hl, hm, rfl⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    exact ⟨q, hq, by rw [if_pos hl]⟩

/-- The verdict: `encodeTuple [m, t]` with `|m| = n`, `(m, t)` not signed and `g(m) = t`. -/
noncomputable def V (w : List Bool) (h : List (Fin 1 × List Bool)) : Bool :=
  match decodeArgs 2 w with
  | some [m, t] => decide (m.length = n ∧ (m, t) ∉ signedOf hg h ∧ gv hg m = t)
  | _ => false

/-- **The game's verdict.** -/
theorem winsWith_eq (secBits keyLen : ℕ) (w : List Bool) (h : List (Fin 1 × List Bool)) :
    winsWith (params secBits keyLen n) (accLaw g) (signedOf hg h) w = PMF.pure (V hg w h) := by
  unfold winsWith V
  rcases hd : decodeArgs 2 w with _ | xs
  · rfl
  · obtain ⟨m, t, rfl, -⟩ := decodeArgs_two hd
    simp only
    by_cases hc : MAC.IsMsg (params secBits keyLen n) m ∧ (m, t) ∉ signedOf hg h
    · rw [if_pos hc]
      have hm : m.length = n := isMsg_params.mp hc.1
      rw [accLaw, g_eq hg _ hm, PMF.pure_map]
      congr 1
      simp [hm, hc.2]
    · rw [if_neg hc]
      congr 1
      rw [isMsg_params] at hc
      symm
      simp only [decide_eq_false_iff_not, not_and]
      intro h1 h2
      exact absurd ⟨h1, h2⟩ hc

/-- **The relay machine's verdict.** -/
theorem relay_verdict (w : List Bool) (h : List (Fin 1 × List Bool)) :
    oWord L ((gv hg (qWord n L ((spec n L).ouRun w, (spec n L).hsRun h))).foldl (anStep L)
      (anInit n L ((spec n L).ouRun w, (spec n L).hsRun h))) = [V hg w h] := by
  have hrun : (spec n L).ouRun w = w.foldl (ouStep n L) (ou0 n L) := rfl
  rw [hrun, hsRun_eq]
  rcases hw : w.foldl (ouStep n L) (ou0 n L) with _ | ⟨p, m, t, f⟩
  · -- the parse failed
    simp only [anInit, anRun_none, oWord, List.cons.injEq, and_true]
    unfold V
    rcases hd : decodeArgs 2 w with _ | xs
    · rfl
    · obtain ⟨m'', t'', rfl, hw'⟩ := decodeArgs_two hd
      simp only
      symm
      simp only [decide_eq_false_iff_not, not_and]
      intro hm _ hgt
      have hc := parse_complete n L m'' t'' hm.le (by rw [← hgt, gv_length hg _ hm])
      rw [← hw', hw] at hc
      exact absurd hc (by simp)
  · obtain ⟨hrep, -, hinv2⟩ := parse_sound n L w _ hw
    by_cases hp : p.val = 2
    · have hw' : w = encodeTuple [m.1, t.1] := by
        rw [hrep, encodeTuple_two]
        simp [repr, hp]
      have hd : decodeArgs 2 w = some [m.1, t.1] := by
        rw [hw']; exact decodeArgs_encodeTuple [m.1, t.1]
      have hq : qWord n L (some (p, m, t, f), hsF n h) = m.1 := by
        simp [qWord, hp]
      rw [hq]
      unfold V
      rw [hd]
      simp only
      by_cases hc : m.1.length = n ∧ m ∉ hsF n h
      · have ha : anInit n L (some (p, m, t, f), hsF n h) = some (t, ⟨[], by simp⟩) := by
          simp [anInit, hp, hc.1, hc.2]
        rw [ha, anRun_some, dif_pos (by rw [gv_length hg _ hc.1])]
        simp only [oWord, List.cons.injEq, and_true]
        have hns : (m.1, t.1) ∉ signedOf hg h := by
          rw [mem_signedOf]
          rintro ⟨hl, hmem, -⟩
          exact hc.2 ((mem_hsF n h m).mpr ⟨hl, hmem⟩)
        simp [hc.1, hns, Subtype.ext_iff]
      · have ha : anInit n L (some (p, m, t, f), hsF n h) = none := by
          simp only [anInit, hp, true_and]
          rw [if_neg hc]
        rw [ha, anRun_none]
        simp only [oWord, List.cons.injEq, and_true]
        symm
        simp only [decide_eq_false_iff_not, not_and]
        intro hl hns hgt
        apply hns
        rw [mem_signedOf]
        refine ⟨hl, ?_, hgt.symm⟩
        by_contra hmem
        exact hc ⟨hl, fun hh => hmem ((mem_hsF n h m).mp hh).2⟩
    · have ha : anInit n L (some (p, m, t, f), hsF n h) = none := by
        simp [anInit, hp]
      rw [ha, anRun_none]
      simp only [oWord, List.cons.injEq, and_true]
      unfold V
      rcases hd : decodeArgs 2 w with _ | xs
      · rfl
      · obtain ⟨m'', t'', rfl, hw'⟩ := decodeArgs_two hd
        simp only
        symm
        simp only [decide_eq_false_iff_not, not_and]
        intro hm _ hgt
        have hc := parse_complete n L m'' t'' hm.le (by rw [← hgt, gv_length hg _ hm])
        rw [← hw', hw] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        exact hp (by rw [hc.1]; rfl)

end Verdict


/-! ### The reduction law -/

/-- **The book's `B` has the reduction law.** -/
theorem reductionLaw_relay (secBits secBits' keyLen n L : ℕ) (A : Machine 1) :
    ReductionLaw (params secBits keyLen n) (prfParams secBits' keyLen n L) A
      (relay (spec n L) A (MAC.paramsWord (params secBits keyLen n)) L) := by
  intro g hg
  change DetFun n L g at hg
  change ((relay (spec n L) A (MAC.paramsWord (params secBits keyLen n)) L).runWith
      (PRF.evalOracle n g) (PRF.paramsWord (prfParams secBits' keyLen n L)) ()).toOuterMeasure
        {x | x.1 = [true]} = _
  have hLa : ∀ q s, ∀ r ∈ (PRF.evalOracle n g q s).support, r.1.length ≤ L := by
    intro q s r hr
    rw [evalOracle_eq hg, PMF.mem_support_pure_iff] at hr
    subst hr
    by_cases hq : q.2.length = n
    · exact (gv_length hg _ hq).le
    · rw [gv_off hg _ hq]; simp
  have hF := fun μf b s => finLaw_unit (spec n L) (PRF.evalOracle n g) μf b s
  rw [runWith_relay_of_flush (spec n L) (PRF.evalOracle n g) A _ L hLa _ hF]
  have hB : ∀ r : List Bool × Unit × List (Fin 1 × List Bool),
      ((PRF.evalOracle n g ((spec n L).ch, (spec n L).qWord
          ((spec n L).ouRun r.1, (spec n L).hsRun r.2.2)) ()).map fun r2 =>
        ((spec n L).oWord ((spec n L).anRun ((spec n L).anInit
          ((spec n L).ouRun r.1, (spec n L).hsRun r.2.2)) r2.1), r2.2)) =
        PMF.pure ([V hg r.1 r.2.2], ()) := by
    intro r
    rw [evalOracle_eq hg, PMF.pure_map]
    congr 2
    exact relay_verdict hg r.1 r.2.2
  have hcond : ∀ q (sh : Unit × List (Fin 1 × List Bool)),
      gameOracle (params secBits keyLen n) g q (signedOf hg sh.2) =
        (histO (PRF.evalOracle n g) q sh).map fun r => (r.1, signedOf hg r.2.2) := by
    intro q sh
    unfold gameOracle histO
    rw [evalOracle_eq hg, PMF.pure_map, PMF.pure_map]
    by_cases hq : q.2.length = n
    · rw [if_pos (isMsg_params.mpr hq), g_eq hg _ hq, PMF.pure_map]
      congr 2
      simp [signedOf, List.filterMap_append, hq]
    · rw [if_neg (fun h => hq (isMsg_params.mp h)), gv_off hg _ hq]
      congr 2
      simp [signedOf, List.filterMap_append, hq]
  have hG : gameWith (params secBits keyLen n) g A =
      (A.runWith (histO (PRF.evalOracle n g)) (MAC.paramsWord (params secBits keyLen n))
        ((), [])).bind (fun r => PMF.pure (V hg r.1 r.2.2)) := by
    unfold gameWith forgeWith
    have hc := runWith_stateMap (histO (PRF.evalOracle n g)) (gameOracle (params secBits keyLen n) g)
      (fun sh => signedOf hg sh.2) hcond (A.machine.runOracle A.time
        (MAC.paramsWord (params secBits keyLen n))) ((), [])
    rw [Machine.runWith, show ([] : List (List Bool × List Bool)) =
      signedOf hg (((), []) : Unit × List (Fin 1 × List Bool)).2 from rfl, hc, PMF.bind_map,
      Machine.runWith]
    exact congrArg _ (funext fun r => winsWith_eq hg secBits keyLen r.1 r.2.2)
  have hBd : ((A.runWith (histO (PRF.evalOracle n g)) (MAC.paramsWord (params secBits keyLen n))
      ((), [])).bind fun r =>
        (PRF.evalOracle n g ((spec n L).ch, (spec n L).qWord
          ((spec n L).ouRun r.1, (spec n L).hsRun r.2.2)) ()).map fun r2 =>
        ((spec n L).oWord ((spec n L).anRun ((spec n L).anInit
          ((spec n L).ouRun r.1, (spec n L).hsRun r.2.2)) r2.1), r2.2)) =
      (gameWith (params secBits keyLen n) g A).map (fun b => ([b], ())) := by
    rw [hG, PMF.map_bind]
    exact congrArg _ (funext fun r => by rw [hB r, PMF.pure_map])
  rw [hBd, PMF.toOuterMeasure_map_apply]
  congr 1
  ext b
  simp

end Foundations.PRFMAC.RelayRed

open Foundations.PRFMAC.RelayRed Foundations.Relay in
theorem solution (secBits secBits' keyLen inLen outLen : ℕ) :
    ∃ C : ℕ, ∀ A : Machine 1, ∃ B : Machine 1,
      PRFMAC.ReductionLaw (PRFMAC.params secBits keyLen inLen)
        (PRFMAC.prfParams secBits' keyLen inLen outLen) A B ∧ B.cost ≤ C * A.cost :=
  ⟨relayFactor (spec inLen outLen) (MAC.paramsWord (PRFMAC.params secBits keyLen inLen)).length
      outLen, fun A =>
    ⟨relay (spec inLen outLen) A (MAC.paramsWord (PRFMAC.params secBits keyLen inLen)) outLen,
      reductionLaw_relay secBits secBits' keyLen inLen outLen A,
      cost_relay_le _ A _ _⟩⟩
