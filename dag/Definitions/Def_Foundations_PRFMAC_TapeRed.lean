import Definitions.Def_Foundations_Impl_PRFMAC
import Definitions.Def_Foundations_TapeRelay_Law

/-!
# The PRF adversary of Theorem 6.2 with a polynomial cost factor

Boneh–Shoup (v0.6), Theorem 6.2 (p. 224): the PRF adversary `B` of a MAC adversary `A` forwards
`A`'s signing queries to its PRF challenger, then queries the forgery's message `m` and outputs
`1` iff the answer is the forged tag `t` (and `m` was not queried).

The explicit machine of `Foundations.PRFMAC.reduction_exists` (the relay of
`Def_Foundations_InlineRelay`) keeps the set of queried messages in its finite control, so its
cost factor is doubly exponential in the message length `n`. This file builds `B` with the **tape
relay** of `Def_Foundations_TapeRelay` (`B = trelay (router n L) A (MAC.paramsWord pM)`), whose
control holds only a counting parser of `A`'s output, and proves:

* the **router** `router n L` (`O(n L)` states): it parses `encodeTuple [m, t]`, routing the bits
  of `m` to the query tape and those of `t` to the expected answer, counting `|m| ≤ n`,
  `|t| ≤ L`; it accepts iff the parse is complete with `|m| = n` (`acc_sound`, `acc_complete`);
* **`reductionLaw_trelay`**: `B` has the reduction law `PRFMAC.ReductionLaw`;
* **`cost_trelay_le`**: `cost B ≤ redFactor λ κ n L · cost A`, the named factor
  `redFactor λ κ n L = TRelay.tFactor (router n L) |MAC.paramsWord (params λ κ n)|`;
* **`redFactor_le`**: `redFactor λ κ n L ≤ 2^40 · (λ + κ + n + L + 1)^6` (a polynomial bound with
  uniform constants).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.PRFMAC.TapeRed

open SigabaNeo Cslib Turing Foundations.TRelay

/-! ### The counting parser -/

/-- The parser's states: phase (`0`: in the frame of `m`, `1`: in that of `t`, `2`: done), the
numbers of bits of `m` and `t` read, and whether the next bit is a data bit. -/
abbrev CS (n L : ℕ) : Type := Option (Fin 3 × Fin (n + 1) × Fin (L + 1) × Bool)

/-- A step of the parser of `encodeTuple [m, t]`. -/
def cStep (n L : ℕ) : CS n L → Bool → CS n L
  | none, _ => none
  | some (p, i, j, f), b =>
    if p.val = 0 then
      if f then (if h : i.val < n then some (0, ⟨i.val + 1, by omega⟩, j, false) else none)
      else if b then some (0, i, j, true) else some (1, i, j, false)
    else if p.val = 1 then
      if f then (if h : j.val < L then some (1, i, ⟨j.val + 1, by omega⟩, false) else none)
      else if b then some (1, i, j, true) else some (2, i, j, false)
    else none

/-- The destination of a bit: data bits of `m` to `Xm` (`2`), of `t` to `Vt` (`3`). -/
def cDest (n L : ℕ) : CS n L → Bool → Fin 4
  | none, _ => 0
  | some (p, i, j, f), _ =>
    if p.val = 0 ∧ f = true ∧ i.val < n then 2
    else if p.val = 1 ∧ f = true ∧ j.val < L then 3 else 0

/-- Acceptance: the parse is complete with `|m| = n`. -/
def cAcc (n L : ℕ) : CS n L → Bool
  | none => false
  | some (p, i, _, _) => decide (p.val = 2 ∧ i.val = n)

/-- **The router of Theorem 6.2's `B`.** -/
def router (n L : ℕ) : Router where
  Ou := CS n L
  ou0 := some (0, 0, 0, false)
  ouStep := cStep n L
  dest := cDest n L
  acc := cAcc n L
  xB := n
  vB := L

/-- The pairs `[true, b]` of a frame's data. -/
def pairs (u : List Bool) : List Bool := u.flatMap fun b => [true, b]

theorem frame_eq (u : List Bool) : MultiTapeTM.frame u = pairs u ++ [false] := rfl

theorem pairs_append (u v : List Bool) : pairs (u ++ v) = pairs u ++ pairs v := by
  simp [pairs, List.flatMap_append]

theorem encodeTuple_two (m t : List Bool) :
    encodeTuple [m, t] = MultiTapeTM.frame m ++ MultiTapeTM.frame t := by
  show MultiTapeTM.frame m ++ (MultiTapeTM.frame t ++ []) = _
  rw [List.append_nil]

/-- The word read to reach a parser state, with the routed words `mr`, `tr`. -/
def repr (p : Fin 3) (mr tr : List Bool) (f : Bool) : List Bool :=
  if p.val = 0 then pairs mr ++ (if f then [true] else [])
  else if p.val = 1 then MultiTapeTM.frame mr ++ pairs tr ++ (if f then [true] else [])
  else MultiTapeTM.frame mr ++ MultiTapeTM.frame tr

/-- The invariant of a reachable state `(p, i, j, f)` after the word `w`. -/
def Inv (n L : ℕ) (w : List Bool) (p : Fin 3) (i : Fin (n + 1)) (j : Fin (L + 1)) (f : Bool) :
    Prop :=
  (router n L).route w 1 = [] ∧ ((router n L).route w 2).length = i.val ∧
    ((router n L).route w 3).length = j.val ∧
    w = repr p ((router n L).route w 2) ((router n L).route w 3) f ∧
    (p.val = 0 → (router n L).route w 3 = []) ∧ (p.val = 2 → f = false)

theorem route_snoc1 (n L : ℕ) (w : List Bool) (b : Bool) (k : Fin 4) :
    (router n L).route (w ++ [b]) k = (router n L).route w k ++
      (if cDest n L ((router n L).ouRun w) b = k then [b] else []) := by
  have := (router n L).route_snoc w (some b) k
  simp only [Option.toList_some] at this
  rw [this]
  have hd : (router n L).dest = cDest n L := rfl
  simp only [Router.routeOut, hd]
  by_cases h : cDest n L ((router n L).ouRun w) b = k
  · simp [h]
  · simp [h]

theorem ouRun_snoc1 (n L : ℕ) (w : List Bool) (b : Bool) :
    (router n L).ouRun (w ++ [b]) = cStep n L ((router n L).ouRun w) b := by
  simp [Router.ouRun, router]

/-- **Soundness of the parser.** -/
theorem parse_sound (n L : ℕ) (w : List Bool) :
    ∀ p i j f, (router n L).ouRun w = some (p, i, j, f) → Inv n L w p i j f := by
  induction w using List.reverseRecOn with
  | nil =>
    intro p i j f h
    simp only [Router.ouRun, List.foldl_nil, router, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨rfl, rfl, rfl, ?_, fun _ => rfl, by simp⟩
    simp [repr, pairs, Router.route, Router.routeFrom]
  | append_singleton w b ih =>
    intro p i j f h
    rw [ouRun_snoc1] at h
    rcases hw : (router n L).ouRun w with _ | ⟨p0, i0, j0, f0⟩
    · rw [hw] at h; simp [cStep] at h
    rw [hw] at h
    obtain ⟨hz, hi, hj, hrep, h0, h2⟩ := ih p0 i0 j0 f0 hw
    have r1 := route_snoc1 n L w b 1
    have r2 := route_snoc1 n L w b 2
    have r3 := route_snoc1 n L w b 3
    rw [hw] at r1 r2 r3
    generalize (router n L).route w 1 = z at *
    generalize (router n L).route w 2 = mr at *
    generalize (router n L).route w 3 = tr at *
    subst hrep
    have hp : p0.val = 0 ∨ p0.val = 1 ∨ p0.val = 2 := by omega
    rcases hp with hp | hp | hp
    · have ht := h0 hp
      subst ht
      rcases f0 with _ | _
      · -- a mark or the end of `m`'s frame
        rcases b with _ | _
        · simp only [cStep, hp, ite_true, Bool.false_eq_true, ite_false, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          simp only [cDest, hp, true_and, Bool.false_eq_true, false_and, and_false, ite_false]
            at r1 r2 r3
          refine ⟨by simp [r1, hz], by simp [r2, hi], by simp [r3, hj], ?_, by simp, by simp⟩
          rw [r2, r3]
          simp [repr, hp, frame_eq, pairs]
        · simp only [cStep, hp, ite_true, Bool.false_eq_true, ite_false, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          simp only [cDest, hp, true_and, Bool.false_eq_true, false_and, and_false, ite_false]
            at r1 r2 r3
          refine ⟨by simp [r1, hz], by simp [r2, hi], by simp [r3, hj], ?_, by simp [r3],
            by simp [hp]⟩
          rw [r2, r3]
          simp [repr, hp]
      · -- a data bit of `m`
        simp only [cStep, hp, ite_true] at h
        split_ifs at h with hl
        try simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp only [cDest, hp, true_and, hl, and_true, ite_true] at r1 r2 r3
        simp only [show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide, ite_false,
          ite_true, List.append_nil] at r1 r2 r3
        refine ⟨by simp [r1, hz], by simp [r2, hi], by simp [r3, hj], ?_, by simp [r3],
          by simp⟩
        rw [r2, r3]
        simp [repr, hp, pairs_append, pairs]
    · have hp0 : p0.val ≠ 0 := by omega
      rcases f0 with _ | _
      · rcases b with _ | _
        · simp only [cStep, hp, hp0, ite_true, ite_false, Bool.false_eq_true, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          simp only [cDest, hp, hp0, false_and, Bool.false_eq_true, and_false, ite_false]
            at r1 r2 r3
          refine ⟨by simp [r1, hz], by simp [r2, hi], by simp [r3, hj], ?_, by simp, by simp⟩
          rw [r2, r3]
          simp [repr, hp, hp0, frame_eq]
        · simp only [cStep, hp, hp0, ite_true, ite_false, Bool.false_eq_true, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          simp only [cDest, hp, hp0, false_and, Bool.false_eq_true, and_false, ite_false]
            at r1 r2 r3
          refine ⟨by simp [r1, hz], by simp [r2, hi], by simp [r3, hj], ?_, by simp [hp],
            by simp [hp]⟩
          rw [r2, r3]
          simp [repr, hp, hp0]
      · have hl : j0.val < L := by
          by_contra hl'
          simp [cStep, hp, hp0, hl'] at h
        have e : cStep n L (some (p0, i0, j0, true)) b =
            some (1, i0, ⟨j0.val + 1, by omega⟩, false) := by
          simp [cStep, hp, hp0, hl]
        rw [e] at h
        cases h
        simp only [cDest, hp, hp0, false_and, ite_false, true_and, hl, and_true, ite_true]
          at r1 r2 r3
        try simp only [show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ite_false,
          ite_true, List.append_nil] at r1 r2 r3
        refine ⟨by simp [r1, hz], by simp [r2, hi], by simp [r3, hj], ?_, by simp [hp],
          by simp [hp]⟩
        rw [r2, r3]
        simp [repr, hp, hp0, pairs_append, pairs]
    · have hp0 : p0.val ≠ 0 := by omega
      have hp1 : p0.val ≠ 1 := by omega
      simp [cStep, hp0, hp1] at h

/-- Reading the pairs of `u` in the frame of `m`. -/
theorem parse_pairs0 (n L : ℕ) (j : Fin (L + 1)) :
    ∀ (u : List Bool) (i : ℕ) (hi : i + u.length ≤ n),
      (pairs u).foldl (cStep n L) (some (0, ⟨i, by omega⟩, j, false)) =
        some (0, ⟨i + u.length, by omega⟩, j, false) := by
  intro u
  induction u with
  | nil => intro i hi; simp [pairs]
  | cons b u ih =>
    intro i hi
    simp only [pairs, List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
    have hl : i < n := by simp at hi; omega
    have e1 : cStep n L (some (0, ⟨i, by omega⟩, j, false)) true =
        some (0, ⟨i, by omega⟩, j, true) := rfl
    have e2 : cStep n L (some (0, ⟨i, by omega⟩, j, true)) b =
        some (0, ⟨i + 1, by omega⟩, j, false) := by
      simp [cStep, hl]
    rw [e1, e2]
    have := ih (i + 1) (by simp at hi; omega)
    simp only [pairs] at this
    rw [this]
    simp; omega

/-- Reading the pairs of `u` in the frame of `t`. -/
theorem parse_pairs1 (n L : ℕ) (i : Fin (n + 1)) :
    ∀ (u : List Bool) (j : ℕ) (hj : j + u.length ≤ L),
      (pairs u).foldl (cStep n L) (some (1, i, ⟨j, by omega⟩, false)) =
        some (1, i, ⟨j + u.length, by omega⟩, false) := by
  intro u
  induction u with
  | nil => intro j hj; simp [pairs]
  | cons b u ih =>
    intro j hj
    simp only [pairs, List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
    have hl : j < L := by simp at hj; omega
    have e1 : cStep n L (some (1, i, ⟨j, by omega⟩, false)) true =
        some (1, i, ⟨j, by omega⟩, true) := rfl
    have e2 : cStep n L (some (1, i, ⟨j, by omega⟩, true)) b =
        some (1, i, ⟨j + 1, by omega⟩, false) := by
      simp [cStep, hl]
    rw [e1, e2]
    have := ih (j + 1) (by simp at hj; omega)
    simp only [pairs] at this
    rw [this]
    simp; omega

/-- **Completeness of the parser.** -/
theorem parse_complete (n L : ℕ) (m t : List Bool) (hm : m.length ≤ n) (ht : t.length ≤ L) :
    (router n L).ouRun (encodeTuple [m, t]) =
      some (2, ⟨m.length, by omega⟩, ⟨t.length, by omega⟩, false) := by
  rw [encodeTuple_two, frame_eq, frame_eq]
  simp only [Router.ouRun, List.foldl_append, router]
  have e0 := parse_pairs0 n L 0 m 0 (by omega)
  simp only [Nat.zero_add] at e0
  rw [show (some (0, 0, 0, false) : CS n L) = some (0, ⟨0, by omega⟩, 0, false) from rfl, e0]
  simp only [List.foldl_cons, List.foldl_nil]
  have e1 : cStep n L (some (0, ⟨m.length, by omega⟩, 0, false)) false =
      some (1, ⟨m.length, by omega⟩, ⟨0, by omega⟩, false) := rfl
  rw [e1]
  have e2 := parse_pairs1 n L ⟨m.length, by omega⟩ t 0 (by omega)
  simp only [Nat.zero_add] at e2
  rw [e2]
  rfl

/-- **An accepted output** is `encodeTuple [m, t]` with `|m| = n`, `|t| ≤ L`, routed to `m`, `t`. -/
theorem acc_sound (n L : ℕ) (w : List Bool) (h : (router n L).acc ((router n L).ouRun w) = true) :
    ∃ m t, w = encodeTuple [m, t] ∧ m.length = n ∧ t.length ≤ L ∧ (router n L).xw w = m ∧
      (router n L).vw w = t := by
  rcases hw : (router n L).ouRun w with _ | ⟨p, i, j, f⟩
  · rw [hw] at h; simp [router, cAcc] at h
  rw [hw] at h
  simp only [router, cAcc, decide_eq_true_eq] at h
  obtain ⟨hz, hi, hj, hrep, -, h2⟩ := parse_sound n L w p i j f hw
  have hf := h2 h.1
  refine ⟨(router n L).route w 2, (router n L).route w 3, ?_, by rw [hi, h.2], by
    rw [hj]; omega, by simp [Router.xw, hz], rfl⟩
  refine hrep.trans ?_
  simp [repr, h.1, encodeTuple_two]

/-- **A candidate forgery is accepted.** -/
theorem acc_complete (n L : ℕ) (m t : List Bool) (hm : m.length = n) (ht : t.length ≤ L) :
    (router n L).acc ((router n L).ouRun (encodeTuple [m, t])) = true := by
  rw [parse_complete n L m t hm.le ht]
  simp [router, cAcc, hm]

theorem bounded (n L : ℕ) : (router n L).Bounded := by
  intro o h
  obtain ⟨m, t, -, hm, ht, hx, hv⟩ := acc_sound n L o h
  refine ⟨?_, ?_⟩
  · rw [hx, hm]; rfl
  · rw [hv]; exact ht

/-! ### The verdicts of the game and of the machine -/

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

/-- The finisher's law against `g`, without the flush. -/
noncomputable def Fz (n : ℕ) (g : List Bool → PMF (List Bool)) (acc : Bool) (xx v : List Bool) (hh : List (List Bool)) (_ : Unit) :
    PMF (List Bool × Unit) :=
  if acc then (if xx ∈ hh then PMF.pure ([false], ())
    else (PRF.evalOracle n g (0, xx) ()).map fun r2 => ([decide (r2.1 = v)], r2.2))
  else PMF.pure ([false], ())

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

/-- **The tape relay's verdict is the game's.** -/
theorem tverdict (w : List Bool) (h : List (Fin 1 × List Bool)) :
    Fz n g ((router n L).acc ((router n L).ouRun w)) ((router n L).xw w) ((router n L).vw w)
      (h.map Prod.snd) () = PMF.pure ([V hg w h], ()) := by
  unfold Fz
  by_cases hacc : (router n L).acc ((router n L).ouRun w) = true
  · rw [if_pos hacc]
    obtain ⟨m, t, rfl, hm, ht, hx, hv⟩ := acc_sound n L _ hacc
    rw [hx, hv]
    have hd : decodeArgs 2 (encodeTuple [m, t]) = some [m, t] := decodeArgs_encodeTuple [m, t]
    unfold V
    rw [hd]
    simp only
    by_cases hmem : m ∈ h.map Prod.snd
    · rw [if_pos hmem]
      have hno : ¬ (m.length = n ∧ (m, t) ∉ signedOf hg h ∧ gv hg m = t) := by
        rintro ⟨-, hns, hgt⟩
        exact hns ((mem_signedOf hg h m t).mpr ⟨hm, hmem, hgt.symm⟩)
      simp only [hno, decide_false]
    · rw [if_neg hmem, evalOracle_eq hg, PMF.pure_map]
      congr 3
      have hns : (m, t) ∉ signedOf hg h := by
        rw [mem_signedOf]; rintro ⟨-, h2, -⟩; exact hmem h2
      simp [hm, hns]
  · rw [if_neg hacc]
    congr 3
    unfold V
    rcases hd : decodeArgs 2 w with _ | xs
    · rfl
    · obtain ⟨m, t, rfl, hw⟩ := decodeArgs_two hd
      simp only
      symm
      simp only [decide_eq_false_iff_not, not_and]
      intro hm _ hgt
      apply hacc
      rw [hw]
      exact acc_complete n L m t hm (by rw [← hgt, gv_length hg _ hm])

end Verdict

/-! ### The reduction law and the cost -/

/-- **The book's `B` as a tape relay**: `A` run on the MAC parameter word, its signing queries
forwarded, the forgery checked by a linear scan of the recorded queries and one query. -/
noncomputable def machB (secBits keyLen n L : ℕ) (A : Machine 1) : Machine 1 :=
  trelay (router n L) A (MAC.paramsWord (params secBits keyLen n))

/-- **The tape relay has the reduction law of Theorem 6.2.** -/
theorem reductionLaw_trelay (secBits secBits' keyLen n L : ℕ) (A : Machine 1) :
    ReductionLaw (params secBits keyLen n) (prfParams secBits' keyLen n L) A
      (machB secBits keyLen n L A) := by
  intro g hg
  change DetFun n L g at hg
  change ((machB secBits keyLen n L A).runWith
      (PRF.evalOracle n g) (PRF.paramsWord (prfParams secBits' keyLen n L)) ()).toOuterMeasure
        {x | x.1 = [true]} = _
  have hF : ∀ acc xx v hh b s, finLaw (PRF.evalOracle n g) acc xx v hh b s =
      Fz n g acc xx v hh s := by
    intro acc xx v hh b s
    rw [finLaw_unit]
    rfl
  rw [machB, runWith_trelay_of_flush (PRF.evalOracle n g) (router n L) (bounded n L) A _ _ hF]
  have hB : ∀ r : List Bool × Unit × List (Fin 1 × List Bool),
      Fz n g ((router n L).acc ((router n L).ouRun r.1)) ((router n L).xw r.1)
        ((router n L).vw r.1) (r.2.2.map Prod.snd) r.2.1 = PMF.pure ([V hg r.1 r.2.2], ()) :=
    fun r => tverdict hg r.1 r.2.2
  have hcond : ∀ q (sh : Unit × List (Fin 1 × List Bool)),
      gameOracle (params secBits keyLen n) g q (signedOf hg sh.2) =
        (Relay.histO (PRF.evalOracle n g) q sh).map fun r => (r.1, signedOf hg r.2.2) := by
    intro q sh
    unfold gameOracle Relay.histO
    rw [evalOracle_eq hg, PMF.pure_map, PMF.pure_map]
    by_cases hq : q.2.length = n
    · rw [if_pos (isMsg_params.mpr hq), g_eq hg _ hq, PMF.pure_map]
      congr 2
      simp [signedOf, List.filterMap_append, hq]
    · rw [if_neg (fun h => hq (isMsg_params.mp h)), gv_off hg _ hq]
      congr 2
      simp [signedOf, List.filterMap_append, hq]
  have hG : gameWith (params secBits keyLen n) g A =
      (A.runWith (Relay.histO (PRF.evalOracle n g)) (MAC.paramsWord (params secBits keyLen n))
        ((), [])).bind (fun r => PMF.pure (V hg r.1 r.2.2)) := by
    unfold gameWith forgeWith
    have hc := Relay.runWith_stateMap (Relay.histO (PRF.evalOracle n g))
      (gameOracle (params secBits keyLen n) g)
      (fun sh => signedOf hg sh.2) hcond (A.machine.runOracle A.time
        (MAC.paramsWord (params secBits keyLen n))) ((), [])
    rw [Machine.runWith, show ([] : List (List Bool × List Bool)) =
      signedOf hg (((), []) : Unit × List (Fin 1 × List Bool)).2 from rfl, hc, PMF.bind_map,
      Machine.runWith]
    exact congrArg _ (funext fun r => winsWith_eq hg secBits keyLen r.1 r.2.2)
  have hBd : ((A.runWith (Relay.histO (PRF.evalOracle n g))
      (MAC.paramsWord (params secBits keyLen n)) ((), [])).bind fun r =>
        Fz n g ((router n L).acc ((router n L).ouRun r.1)) ((router n L).xw r.1)
          ((router n L).vw r.1) (r.2.2.map Prod.snd) r.2.1) =
      (gameWith (params secBits keyLen n) g A).map (fun b => ([b], ())) := by
    rw [hG, PMF.map_bind]
    exact congrArg _ (funext fun r => by rw [hB r, PMF.pure_map])
  rw [hBd, PMF.toOuterMeasure_map_apply]
  congr 1
  ext b
  simp

/-- **The named cost factor of the reduction.** -/
noncomputable def redFactor (secBits keyLen n L : ℕ) : ℕ :=
  tFactor (router n L) (MAC.paramsWord (params secBits keyLen n)).length

theorem cost_machB_le (secBits keyLen n L : ℕ) (A : Machine 1) :
    (machB secBits keyLen n L A).cost ≤ redFactor secBits keyLen n L * A.cost :=
  cost_trelay_le _ A _

/-! ### A polynomial bound on the factor -/

theorem length_frame (u : List Bool) : (MultiTapeTM.frame u).length = 2 * u.length + 1 := by
  rw [frame_eq]
  induction u with
  | nil => simp [pairs]
  | cons b u ih =>
    simp only [pairs, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem length_paramsWord (secBits keyLen n : ℕ) :
    (MAC.paramsWord (params secBits keyLen n)).length = 2 * secBits + 2 * keyLen + 4 * n + 5 := by
  have e : MAC.paramsWord (params secBits keyLen n) = MultiTapeTM.frame (unary secBits) ++
      (MultiTapeTM.frame (unary keyLen) ++ (MultiTapeTM.frame (encFinset {n}) ++ [])) := rfl
  have e2 : encFinset {n} = MultiTapeTM.frame (unary n) ++ [] := by
    simp only [encFinset, Finset.sort_singleton, List.map_cons, List.map_nil]
    rfl
  rw [e, e2]
  simp only [List.length_append, length_frame, List.length_nil, unary, List.length_replicate]
  ring

theorem card_CS (n L : ℕ) : Fintype.card (CS n L) = 6 * (n + 1) * (L + 1) + 1 := by
  simp only [CS, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- **A polynomial bound with uniform constants**:
`redFactor λ κ n L ≤ 2^40 (λ + κ + n + L + 1)^6`. -/
theorem redFactor_le (secBits keyLen n L : ℕ) :
    redFactor secBits keyLen n L ≤ 2 ^ 40 * (secBits + keyLen + n + L + 1) ^ 6 := by
  set S := secBits + keyLen + n + L + 1 with hS
  have hS1 : 1 ≤ S := by omega
  have hcard : Fintype.card (router n L).Ou = 6 * (n + 1) * (L + 1) + 1 := card_CS n L
  have hwl := length_paramsWord secBits keyLen n
  unfold redFactor tFactor kDesc kSim
  rw [hcard, hwl]
  simp only [router]
  set K := (2 * secBits + 2 * keyLen + 4 * n + 5 + 2) * (6 * (n + 1) * (L + 1) + 1) * 2 + 26
    with hK
  have h1 : 2 * secBits + 2 * keyLen + 4 * n + 5 + 2 ≤ 7 * S := by omega
  have h2 : 6 * (n + 1) * (L + 1) + 1 ≤ 7 * S ^ 2 := by
    have : (n + 1) * (L + 1) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hS3 : 1 ≤ S ^ 3 := Nat.one_le_pow _ _ hS1
  have hK' : K ≤ 124 * S ^ 3 := by
    have : (2 * secBits + 2 * keyLen + 4 * n + 5 + 2) * (6 * (n + 1) * (L + 1) + 1) * 2 ≤
        (7 * S) * (7 * S ^ 2) * 2 := by gcongr
    have e : (7 * S) * (7 * S ^ 2) * 2 = 98 * S ^ 3 := by ring
    omega
  have hsz : Nat.size K ≤ K := SigabaNeo.size_le_self' K
  have hS6 : 1 ≤ S ^ 6 := Nat.one_le_pow _ _ hS1
  have hlin : 6 * n + 3 * L + 45 ≤ 54 * S ^ 6 := by
    have : S ≤ S ^ 6 := Nat.le_self_pow (by norm_num) S
    omega
  have hD : 42515280 * K * (22 + Nat.size K) ≤ 769696629120 * S ^ 6 := by
    calc 42515280 * K * (22 + Nat.size K) ≤ 42515280 * (124 * S ^ 3) * (22 * S ^ 3 + 124 * S ^ 3) :=
          by gcongr <;> omega
      _ = 769696629120 * S ^ 6 := by ring
  have : 6 * n + 3 * L + 45 + 42515280 * K * (22 + Nat.size K) ≤ 2 ^ 40 * S ^ 6 := by
    have e : (2 : ℕ) ^ 40 = 1099511627776 := by norm_num
    rw [e]
    omega
  exact this

end Foundations.PRFMAC.TapeRed
