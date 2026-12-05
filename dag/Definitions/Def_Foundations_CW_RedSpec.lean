import Definitions.Def_Foundations_CW_RedSign

/-!
# The forgery check of the Carter–Wegman PRF adversary as a relay specification

Boneh–Shoup (v0.6), Theorem 7.9 (p. 270): after the MAC adversary halts with a candidate forgery
`(m, (r, v))`, the PRF adversary `B_F` outputs `1` iff the pair was not signed and
`v = H(k₁, m) + f(r)`, which it checks with one more query of `f`. In the reduction of
`Def_Foundations_CW_RedFinal` this check is done by the **relay machine** of
`Def_Foundations_InlineRelay` around the inner signing layer, with the specification `spec` of
this file:

* the buffer and history automata record the evaluation queries `r_i ++ m_i` (at most
  `L_q = n + max msgLens` bits each) as a finite set of bounded words;
* the output automaton records the adversary's output (at most `L_o` bits, enough for every
  valid forgery `encodeTuple [m, t]`, `|m| ≤ max msgLens`, `|t| = n + m'`);
* the finisher parses the output as `(m, t)`, `m` a message, `|t| = n + m'`; if `t.take n ++ m`
  was not queried (`chk`), it queries the evaluation channel with `t.take n ++ m` and outputs
  `[1]` iff the answer is `t.drop n`; otherwise it queries the empty word and outputs `[0]`.

A signed pair `(m_i, t_i)` of the inner layer has `t_i = r_i ++ v_i` and was evaluated at
`r_i ++ m_i`, so (for a deterministic `H`) a verified forgery is new iff `r ++ m` is not in the
history (`Def_Foundations_CW_RedFinal`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.CWR

open SigabaNeo Cslib Turing Foundations.Relay
open Foundations.EtMR

section SpecDef

variable (pM : MAC.Params) (pF : PRF.Params)

/-- The bound of the recorded outputs. -/
def Lo : ℕ := 2 * maxL pM.msgLens + 2 * (pF.inLen + pF.outLen) + 2

/-- The candidate forgery `(m, t)` of an output word, if `m` is a message and `|t| = n + m'`. -/
noncomputable def parseF (o : List Bool) : Option (List Bool × List Bool) :=
  match decodeArgs 2 o with
  | some [m, t] => if MAC.IsMsg pM m ∧ t.length = pF.inLen + pF.outLen then some (m, t) else none
  | _ => none

open Classical in
/-- **The check of the finisher**: the query `t.take n ++ m` and the expected answer `t.drop n`,
when the output is a candidate forgery whose `r ++ m` was not queried. -/
noncomputable def chk (μ : Option (WordLe (Lo pM pF)) × Finset (WordLe (LqE pM pF))) :
    Option (List Bool × List Bool) :=
  match μ.1 with
  | none => none
  | some o =>
    match parseF pM pF o.1 with
    | none => none
    | some (m, t) =>
      if ∃ w ∈ μ.2, w.1 = t.take pF.inLen ++ m then none
      else some (t.take pF.inLen ++ m, t.drop pF.inLen)

theorem chk_some {μ : Option (WordLe (Lo pM pF)) × Finset (WordLe (LqE pM pF))}
    {x v : List Bool} (h : chk pM pF μ = some (x, v)) :
    ∃ m t : List Bool, x = t.take pF.inLen ++ m ∧ v = t.drop pF.inLen ∧ MAC.IsMsg pM m ∧
      t.length = pF.inLen + pF.outLen := by
  unfold chk at h
  rcases hμ : μ.1 with _ | o
  · rw [hμ] at h; simp at h
  · rw [hμ] at h
    simp only at h
    rcases hp : parseF pM pF o.1 with _ | ⟨m, t⟩
    · rw [hp] at h; simp at h
    · rw [hp] at h
      simp only at h
      split_ifs at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      unfold parseF at hp
      split at hp
      · split_ifs at hp with hc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
        exact ⟨_, _, rfl, rfl, hc.1, hc.2⟩
      · simp at hp

theorem length_msg_le {m : List Bool} (h : MAC.IsMsg pM m) : m.length ≤ maxL pM.msgLens :=
  le_maxL _ h

/-- The finisher's query. -/
noncomputable def qW (μ : Option (WordLe (Lo pM pF)) × Finset (WordLe (LqE pM pF))) : List Bool :=
  match chk pM pF μ with
  | some (x, _) => x
  | none => []

theorem qW_le (μ : Option (WordLe (Lo pM pF)) × Finset (WordLe (LqE pM pF))) :
    (qW pM pF μ).length ≤ LqE pM pF := by
  unfold qW
  rcases h : chk pM pF μ with _ | ⟨x, v⟩
  · simp
  · obtain ⟨m, t, rfl, -, hm, -⟩ := chk_some pM pF h
    have := length_msg_le pM hm
    simp only [List.length_append, List.length_take]
    unfold LqE; omega

/-- The start of the answer automaton: the expected answer (if any), the empty record. -/
noncomputable def anI (μ : Option (WordLe (Lo pM pF)) × Finset (WordLe (LqE pM pF))) :
    Option (WordLe pF.outLen) × Option (WordLe pF.outLen) :=
  (match chk pM pF μ with
    | some (_, v) => if h : v.length ≤ pF.outLen then some ⟨v, h⟩ else none
    | none => none, some ⟨[], by simp⟩)

/-- The output: `[1]` iff an answer was expected and the recorded answer is it. -/
def oW (a : Option (WordLe pF.outLen) × Option (WordLe pF.outLen)) : List Bool :=
  if a.1 ≠ none ∧ a.1 = a.2 then [true] else [false]

/-- A step of the history automaton: record the completed query. -/
def hsS (_ : Fin 1) (b : Option (WordLe (LqE pM pF))) (H : Finset (WordLe (LqE pM pF))) :
    Finset (WordLe (LqE pM pF)) :=
  match b with
  | some w => insert w H
  | none => H

/-- **The relay specification of the forgery check.** -/
@[reducible] noncomputable def spec : Spec 1 where
  Bf := Option (WordLe (LqE pM pF))
  bf0 := some ⟨[], by simp⟩
  bfStep := recStep (LqE pM pF)
  Ou := Option (WordLe (Lo pM pF))
  ou0 := some ⟨[], by simp⟩
  ouStep := recStep (Lo pM pF)
  Hs := Finset (WordLe (LqE pM pF))
  hs0 := ∅
  hsStep := hsS pM pF
  ch := 0
  qLen := LqE pM pF
  qWord := qW pM pF
  qWord_le := qW_le pM pF
  An := Option (WordLe pF.outLen) × Option (WordLe pF.outLen)
  anInit := anI pM pF
  anStep := fun a b => (a.1, recStep pF.outLen a.2 b)
  oLen := 1
  oWord := oW pF
  oWord_le := fun a => by unfold oW; split_ifs <;> simp

/-! ### The automata on words -/

theorem ouRun_spec (o : List Bool) :
    (spec pM pF).ouRun o = if h : o.length ≤ Lo pM pF then some ⟨o, h⟩ else none :=
  recRun _ o

theorem bfRun_spec (w : List Bool) :
    (spec pM pF).bfRun w = if h : w.length ≤ LqE pM pF then some ⟨w, h⟩ else none :=
  recRun _ w

/-- The answer automaton: the expected answer kept, the answer recorded. -/
def anFold (a : Option (WordLe pF.outLen) × Option (WordLe pF.outLen)) (w : List Bool) :
    Option (WordLe pF.outLen) × Option (WordLe pF.outLen) := (a.1, w.foldl (recStep pF.outLen) a.2)

theorem anRun_fst (a : (spec pM pF).An) (w : List Bool) :
    (spec pM pF).anRun a w = anFold pF a w := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih => exact ih ((spec pM pF).anStep a b)

/-- The output of the answer automaton on an answer `y`. -/
theorem oW_anRun (μ : Option (WordLe (Lo pM pF)) × Finset (WordLe (LqE pM pF))) (y : List Bool) :
    (spec pM pF).oWord ((spec pM pF).anRun ((spec pM pF).anInit μ) y) =
      match chk pM pF μ with
      | some (_, v) => if v.length ≤ pF.outLen ∧ y = v then [true] else [false]
      | none => [false] := by
  show oW pF ((spec pM pF).anRun (anI pM pF μ) y) = _
  rw [show (spec pM pF).anRun (anI pM pF μ) y = anFold pF (anI pM pF μ) y from anRun_fst pM pF _ y,
    anFold, anI]
  simp only
  rw [recRun]
  rcases chk pM pF μ with _ | ⟨x, v⟩
  · simp [oW]
  · simp only
    by_cases hv : v.length ≤ pF.outLen
    · rw [dif_pos hv]
      by_cases hy : y.length ≤ pF.outLen
      · rw [dif_pos hy]
        unfold oW
        by_cases e : y = v
        · subst e; simp [hv]
        · simp only [ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq, true_and]
          rw [if_neg (fun h => e (congrArg Subtype.val h).symm), if_neg (fun h => e h.2)]
      · rw [dif_neg hy]
        unfold oW
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        rw [if_neg (by simp)]
        rw [if_neg]
        rintro ⟨-, rfl⟩
        exact hy hv
    · rw [dif_neg hv]; simp [oW, hv]

/-- The history automaton on a list of queries of at most `L_q` bits records them. -/
theorem hsFold_mem (x : List Bool) :
    ∀ (h : List (Fin 1 × List Bool)) (H : Finset (WordLe (LqE pM pF))),
      (∀ q ∈ h, q.2.length ≤ LqE pM pF) →
      ((∃ w ∈ h.foldl (fun H q => (spec pM pF).hsStep q.1 ((spec pM pF).bfRun q.2) H) H, w.1 = x) ↔
        (∃ w ∈ H, w.1 = x) ∨ ∃ q ∈ h, q.2 = x)
  | [], H, _ => by simp
  | q :: h, H, hl => by
    rw [List.foldl_cons, hsFold_mem x h _ (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))]
    have hq := hl q (List.mem_cons_self ..)
    show ((∃ w ∈ hsS pM pF q.1 ((spec pM pF).bfRun q.2) H, w.1 = x) ∨ _) ↔ _
    rw [bfRun_spec, dif_pos hq]
    simp only [hsS, Finset.mem_insert, List.mem_cons]
    constructor
    · rintro (⟨w, hw | hw, rfl⟩ | ⟨q', hq', rfl⟩)
      · subst hw; exact Or.inr ⟨q, Or.inl rfl, rfl⟩
      · exact Or.inl ⟨w, hw, rfl⟩
      · exact Or.inr ⟨q', Or.inr hq', rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨q', rfl | hq', rfl⟩)
      · exact Or.inl ⟨w, Or.inr hw, rfl⟩
      · exact Or.inl ⟨⟨q'.2, hq⟩, Or.inl rfl, rfl⟩
      · exact Or.inr ⟨q', hq', rfl⟩

theorem hsRun_mem (x : List Bool) (h : List (Fin 1 × List Bool))
    (hl : ∀ q ∈ h, q.2.length ≤ LqE pM pF) :
    (∃ w ∈ (spec pM pF).hsRun h, w.1 = x) ↔ ∃ q ∈ h, q.2 = x := by
  rw [Spec.hsRun, hsFold_mem pM pF x h _ hl]
  show ((∃ w ∈ (∅ : Finset (WordLe (LqE pM pF))), w.1 = x) ∨ _) ↔ _
  simp

end SpecDef

end Foundations.CWR
