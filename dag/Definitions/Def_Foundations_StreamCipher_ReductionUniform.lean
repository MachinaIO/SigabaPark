import Definitions.Def_Foundations_StreamCipher_Handler
import Definitions.Def_Foundations_StreamCipher_Machines

/-! # Stream-cipher reduction in an implementation-compatible namespace
The original reduction and cipher use the same declaration names for different
post-processors. Here the reduction prover and its clock certificate live under
ReductionPost and ReductionUniform so the two machines can be imported together.
-/
namespace Foundations

open SigabaNeo SigabaNeo.Tape SigabaNeo.Inline Cslib

namespace StreamCipher.ReductionPost

/-! ### The digit operations and their words -/

/-- The parity digit operation: digit `c`, carry `!c` (from the right: the carry is the parity of
the length of the suffix). -/
def parOp : DigitOp := fun _ _ c => (c, !c)

/-- The pairing digit operation, with the parity word as second operand: at a position whose parity
digit is `false` keep the bit and carry it; at a position whose parity digit is `true` write the
carried bit. -/
def pairOp : DigitOp := fun x y c => if y then (c, c) else (x, x)

/-- The parity word of `a`. -/
def parW (a : List Bool) : List Bool := (carryOp parOp a a).2

/-- `a` with every bit at an odd position (counted from the right end) copied onto its left
neighbour. -/
def pairW (a : List Bool) : List Bool := (carryOp pairOp a (parW a)).2

theorem carryOp_parOp_cons2 (x y : Bool) (l ys : List Bool) :
    carryOp parOp (x :: y :: l) ys =
      ((carryOp parOp l ys.tail.tail).1,
        (!(carryOp parOp l ys.tail.tail).1) :: (carryOp parOp l ys.tail.tail).1 ::
          (carryOp parOp l ys.tail.tail).2) := by
  simp [carryOp, parOp]

theorem carryOp_parOp_single (x : Bool) (ys : List Bool) : carryOp parOp [x] ys = (true, [false]) := by
  simp [carryOp, parOp]

/-- The carry of `parOp` is the parity of the length, and the parity word starts with `true` iff
the length is even and positive. -/
theorem parOp_spec : ∀ (n : ℕ) (l ys : List Bool), l.length = n →
    (carryOp parOp l ys).1 = decide (n % 2 = 1) ∧
      ((carryOp parOp l ys).2.head? = some true ↔ (n % 2 = 0 ∧ n ≠ 0))
  | 0, l, ys, h => by
    rw [List.length_eq_zero_iff.mp h]; simp
  | 1, l, ys, h => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h
    simp [carryOp_parOp_single]
  | n + 2, l, ys, h => by
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp only [List.length_nil] at h; omega
    · simp only [List.length_cons, List.length_nil] at h; omega
    · simp only [List.length_cons] at h
      have ih := parOp_spec n l ys.tail.tail (by omega)
      rw [carryOp_parOp_cons2]
      simp only [List.head?_cons, Option.some.injEq, Bool.not_eq_eq_eq_not, Bool.not_true]
      rw [ih.1]
      constructor
      · simp
      · constructor
        · intro h'; simp at h'; omega
        · intro h'; simp; omega

/-- On words of even length, the parity word of `x :: y :: l` is `true :: false :: parW l`. -/
theorem parW_cons2_even (x y : Bool) (l : List Bool) (hl : l.length % 2 = 0) :
    parW (x :: y :: l) = true :: false :: parW l := by
  unfold parW
  rw [carryOp_parOp_cons2]
  have := (parOp_spec l.length l l rfl).1
  simp only [List.tail_cons]
  rw [this]
  simp [hl]

theorem pairW_cons2_even (x y : Bool) (l : List Bool) (hl : l.length % 2 = 0) :
    pairW (x :: y :: l) = y :: y :: pairW l := by
  unfold pairW
  rw [parW_cons2_even x y l hl]
  simp [carryOp, pairOp]

/-- **The pairing test**: a word of even length is `dbl u` for some `u` iff `pairW` fixes it. -/
theorem pairW_eq_iff : ∀ (n : ℕ) (a : List Bool), a.length = 2 * n →
    (pairW a = a ↔ ∃ u, a = dbl u)
  | 0, a, h => by
    have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
    subst ha
    exact ⟨fun _ => ⟨[], rfl⟩, fun _ => rfl⟩
  | n + 1, a, h => by
    rcases a with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp only [List.length_nil] at h; omega
    · simp only [List.length_cons, List.length_nil] at h; omega
    · simp only [List.length_cons] at h
      have hl : l.length = 2 * n := by omega
      have ih := pairW_eq_iff n l hl
      rw [pairW_cons2_even x y l (by omega)]
      constructor
      · intro h'
        simp only [List.cons.injEq] at h'
        obtain ⟨u, hu⟩ := ih.mp h'.2.2
        exact ⟨x :: u, by rw [← h'.1, hu]; simp [dbl]⟩
      · rintro ⟨u, hu⟩
        rcases u with _ | ⟨z, u⟩
        · simp [dbl] at hu
        · simp only [dbl, List.flatMap_cons, List.cons_append, List.nil_append,
            List.cons.injEq] at hu
          obtain ⟨rfl, rfl, hu⟩ := hu
          have : pairW l = l := ih.mpr ⟨u, hu⟩
          rw [this]

theorem length_dbl (u : List Bool) : (dbl u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [dbl] at ih ⊢; omega

/-- The decision of the post-processor on the word `w`. -/
def postOK (w : List Bool) : Prop :=
  w.take 3 = [true, false, true] ∧ pairW (w.drop 3) = w.drop 3 ∧
    (w.drop 3 = [] ∨ (parW (w.drop 3)).head? = some true)

instance : DecidablePred postOK := fun w => by unfold postOK; infer_instance

/-- **What the post-processor decides**: `w = [true, false, true] ++ dbl u` for some `u`. -/
theorem postOK_iff (w : List Bool) : postOK w ↔ ∃ u, w = [true, false, true] ++ dbl u := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have heven : (w.drop 3).length % 2 = 0 := by
      rcases h3 with h3 | h3
      · rw [h3]; rfl
      · exact ((parOp_spec _ (w.drop 3) (w.drop 3) rfl).2.mp h3).1
    obtain ⟨u, hu⟩ := (pairW_eq_iff ((w.drop 3).length / 2) (w.drop 3) (by omega)).mp h2
    refine ⟨u, ?_⟩
    rw [← List.take_append_drop 3 w, h1, hu]
  · rintro ⟨u, rfl⟩
    have hd : ([true, false, true] ++ dbl u).drop 3 = dbl u := rfl
    refine ⟨rfl, ?_, ?_⟩
    · rw [hd]
      exact (pairW_eq_iff u.length (dbl u) (length_dbl u)).mpr ⟨u, rfl⟩
    · rw [hd]
      rcases u with _ | ⟨z, u⟩
      · exact Or.inl rfl
      · refine Or.inr ((parOp_spec _ _ _ rfl).2.mpr ⟨?_, ?_⟩)
        · rw [length_dbl]; omega
        · rw [length_dbl]; simp

/-- On the outputs of the inlined machine, the decision is `o = [true]`. -/
theorem postOK_pairOut (o u : List Bool) : postOK (pairOut o u) ↔ o = [true] := by
  rw [postOK_iff]
  constructor
  · rintro ⟨u', h⟩
    have : pairOut o u = pairOut [true] u' := by rw [h]; rfl
    exact (pairOut_injective this).1
  · rintro rfl
    exact ⟨u, rfl⟩

/-! ### The program -/

/-- A nonempty straight-line sequence of primitives. -/
def primsP (q : Prim 9) : List (Prim 9) → Prog 9
  | [] => .prim q
  | q' :: qs => .seq (.prim q) (primsP q' qs)

theorem primsP_wf (q : Prim 9) : ∀ qs, (primsP q qs).WF
  | [] => trivial
  | q' :: qs => ⟨trivial, primsP_wf q' qs⟩

theorem primsP_coinFree (q : Prim 9) : ∀ qs, (primsP q qs).coinFreeB = true
  | [] => rfl
  | q' :: qs => by simp [primsP, Prog.coinFreeB, primsP_coinFree q' qs]

theorem primsP_run (q : Prim 9) : ∀ (qs : List (Prim 9)) (s : Store 9),
    Prog.run (primsP q qs) s = (qs.foldl (fun t r => r.apply t) (q.apply s))
  | [], s => rfl
  | q' :: qs, s => by
    simp only [primsP, Prog.run_seq, Prog.run_prim, List.foldl_cons]
    exact primsP_run q' qs _

/-- A straight-line sequence of `|qs| + 1` primitives, from tapes of at most `M` bits. -/
theorem primsP_ubp (q : Prim 9) : ∀ (qs : List (Prim 9)) (M : ℕ),
    Prog.UBP (primsP q qs) M ((qs.length + 1) * (2 * (M + qs.length + 1) + 3))
      (M + qs.length + 1)
  | [], M => (Prog.ubp_prim q M).mono (by simp) (by simp)
  | q' :: qs, M => by
    have h := (Prog.ubp_prim q M).seq (primsP_ubp q' qs (M + 1))
    refine h.mono ?_ (by simp; omega)
    simp only [List.length_cons]
    have e : (qs.length + 1 + 1) * (2 * (M + (qs.length + 1) + 1) + 3) =
        (qs.length + 1) * (2 * (M + 1 + qs.length + 1) + 3) +
          (2 * (M + (qs.length + 1) + 1) + 3) := by ring
    rw [e]
    omega

/-- The no-op of the branches. -/
def skipP : Prog 9 := .prim (.clear 2)

/-- The straight-line part of the post-processor. -/
def preProg : Prog 9 :=
  primsP (.pop 0 2) [.snocHead 1 2, .pop 0 2, .snocHead 1 2, .pop 0 2, .snocHead 1 2,
    .snoc 3 true, .snoc 3 false, .snoc 3 true, .eq 1 3 4, .copy 5 0, .carry parOp 5 0,
    .copy 6 0, .carry pairOp 6 5, .eq 0 6 7]

/-- The final decision of the post-processor. -/
def finProg : Prog 9 :=
  .ifBit 4 (.ifBit 7 (.ifBit 5 (.prim (.snoc 8 true))
    (.ifBlank 0 (.prim (.snoc 8 true)) skipP)) skipP) skipP

/-- **The post-processor** (input on tape `0`, output on tape `8`). -/
def postProg : Prog 9 := .seq preProg finProg

theorem postProg_coinFree : (XProg.prog postProg : XProg 9).CoinFree := by
  show (Prog.seq preProg finProg).coinFreeB = true
  simp [Prog.coinFreeB, preProg, primsP_coinFree, finProg, skipP]

theorem postProg_wf : (XProg.prog postProg : XProg 9).WF := by
  show Prog.WF (Prog.seq preProg finProg)
  refine ⟨primsP_wf _ _, ?_⟩
  simp [finProg, skipP, Prog.WF]

theorem take3 (w : List Bool) :
    [] ++ w.take 1 ++ (w.tail).take 1 ++ (w.tail.tail).take 1 = w.take 3 := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩ <;> rfl

theorem drop3 (w : List Bool) : w.tail.tail.tail = w.drop 3 := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩ <;> rfl

/-- The store after the straight-line part, on the tapes the decision reads. -/
theorem preProg_run (w : List Bool) :
    let s := Prog.run preProg (inputStore 0 w)
    s 0 = w.drop 3 ∧ s 4 = [decide (w.take 3 = [true, false, true])] ∧
      s 5 = parW (w.drop 3) ∧ s 7 = [decide (w.drop 3 = pairW (w.drop 3))] ∧ s 8 = [] := by
  simp only [preProg, primsP_run, List.foldl_cons, List.foldl_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Prim.apply, inputStore, Function.update_apply, Fin.isValue, Fin.reduceEq,
      ite_false, ite_true, List.nil_append]
  · exact drop3 w
  · rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩ <;> simp
  · rw [drop3]; rfl
  · rw [drop3]; rfl

/-- **The output of the post-processor**: `[true]` if `postOK w`, `[]` otherwise. -/
theorem postProg_run (w : List Bool) :
    Prog.run postProg (inputStore 0 w) 8 = if postOK w then [true] else [] := by
  obtain ⟨h0, h4, h5, h7, h8⟩ := preProg_run w
  simp only [postProg, Prog.run_seq]
  generalize Prog.run preProg (inputStore 0 w) = s at h0 h4 h5 h7 h8
  have hsnoc : (Prim.apply (.snoc 8 true) s) 8 = [true] := by
    simp [Prim.apply, h8]
  have hskip : (Prim.apply (.clear 2) s) 8 = [] := by
    simp [Prim.apply, h8]
  simp only [finProg, Prog.run_ifBit, Prog.run_ifBlank, skipP, Prog.run_prim]
  have hhd : ∀ P : List Bool, P.headD false = true ↔ P.head? = some true := by
    intro P; rcases P with _ | ⟨z, P⟩ <;> simp
  have e4 : hd (s 4) = true ↔ w.take 3 = [true, false, true] := by rw [h4]; simp [hd]
  have e7 : hd (s 7) = true ↔ pairW (w.drop 3) = w.drop 3 := by
    rw [h7]; simp [hd, eq_comm]
  have e5 : hd (s 5) = true ↔ (parW (w.drop 3)).head? = some true := by rw [h5]; exact hhd _
  have e0 : s 0 = [] ↔ w.drop 3 = [] := by rw [h0]
  by_cases hok : postOK w
  · rw [if_pos hok]
    obtain ⟨h1, h2, h3⟩ := hok
    rw [if_pos (e4.mpr h1), if_pos (e7.mpr h2)]
    by_cases hp : hd (s 5) = true
    · rw [if_pos hp]; exact hsnoc
    · rw [if_neg hp]
      rcases h3 with h3 | h3
      · rw [if_pos (e0.mpr h3)]; exact hsnoc
      · exact absurd (e5.mpr h3) hp
  · rw [if_neg hok]
    by_cases h1 : w.take 3 = [true, false, true]
    · rw [if_pos (e4.mpr h1)]
      by_cases h2 : pairW (w.drop 3) = w.drop 3
      · rw [if_pos (e7.mpr h2)]
        have h3 : ¬ s 0 = [] := fun h => hok ⟨h1, h2, Or.inl (e0.mp h)⟩
        have h3' : ¬ hd (s 5) = true := fun h => hok ⟨h1, h2, Or.inr (e5.mp h)⟩
        rw [if_neg h3', if_neg h3]; exact hskip
      · rw [if_neg (fun h => h2 (e7.mp h))]; exact hskip
    · rw [if_neg (fun h => h1 (e4.mp h))]; exact hskip

/-! ### The machine and its bounds -/

theorem postProg_ubp (n : ℕ) : Prog.UBP postProg n (32 * n + 600) (n + 16) := by
  have h1 := primsP_ubp (.pop 0 2) [.snocHead 1 2, .pop 0 2, .snocHead 1 2, .pop 0 2,
    .snocHead 1 2, .snoc 3 true, .snoc 3 false, .snoc 3 true, .eq 1 3 4, .copy 5 0,
    .carry parOp 5 0, .copy 6 0, .carry pairOp 6 5, .eq 0 6 7] n
  have p := fun (q : Prim 9) (M : ℕ) => Prog.ubp_prim q M
  have h2 := Prog.ubp_ifBit (i := 4) (Prog.ubp_ifBit (i := 7)
      (Prog.ubp_ifBit (i := 5) (p (.snoc 8 true) (n + 15))
        (Prog.ubp_ifBlank (i := 0) (p (.snoc 8 true) (n + 15)) (p (.clear 2) (n + 15))))
      (p (.clear 2) (n + 15))) (p (.clear 2) (n + 15))
  have h := h1.seq h2
  refine h.mono ?_ ?_ <;> simp <;> omega

/-- The clock of the post-processor on inputs of at most `n` bits. -/
def postClock (n : ℕ) : ℕ := 36 * n + 700

theorem postTime_le (n : ℕ) : XProg.totalTimeT (.prog postProg) 0 8 n ≤ postClock n := by
  have h := Kit.totalTimeT_le (Kit.xubp_prog (postProg_ubp n)) (0 : Fin 9) 8
  unfold postClock
  omega

/-- The machine of the post-processor for inputs of at most `n` bits. -/
noncomputable def postM (n : ℕ) : Machine := Kit.machineC (.prog postProg) 0 8 (postClock n)

/-- The description length of the post-processor. -/
def postDescLen : ℕ :=
  6 * ((XProg.prog postProg : XProg 9).size + 4) * 3 ^ 9 * 3 ^ 0 *
    Machine.entryBits 9 ((XProg.prog postProg : XProg 9).size + 4) 0

theorem run_postM (n : ℕ) (w : List Bool) (hw : w.length ≤ n) :
    (postM n).run w = PMF.pure (if postOK w then [true] else []) := by
  rw [postM, Kit.run_machineC (.prog postProg) postProg_wf 0 8 (postTime_le n) w hw,
    Kit.law_eq_run_flat_of_coinFree (.prog postProg) postProg_coinFree, PMF.pure_map]
  exact congrArg PMF.pure (postProg_run w)

theorem cost_postM (n : ℕ) : (postM n).time = postClock n ∧ (postM n).descLen = postDescLen := by
  refine ⟨rfl, ?_⟩
  have h := Kit.cost_machineC (.prog postProg) (0 : Fin 9) 8 (postClock n)
  have ht : (Kit.machineC (.prog postProg) (0 : Fin 9) 8 (postClock n)).time = postClock n := rfl
  unfold Machine.cost at h
  show (Kit.machineC (.prog postProg) (0 : Fin 9) 8 (postClock n)).descLen = postDescLen
  unfold postDescLen
  omega

/-- **The post-processor kit** of the stream-cipher reduction. -/
noncomputable def postKit : PostKit where
  M := postM
  c₀ := 700
  c₁ := 36
  D := postDescLen
  law n o u hn := by
    rw [run_postM n _ hn]
    by_cases ho : o = [true]
    · simp [ho, (postOK_pairOut [true] u).mpr rfl]
    · have : ¬ postOK (pairOut o u) := fun h => ho ((postOK_pairOut o u).mp h)
      simp [ho, this]
  time_le n := by rw [(cost_postM n).1]; unfold postClock; omega
  descLen_le n := (cost_postM n).2.le

end StreamCipher.ReductionPost

end Foundations

namespace Foundations.StreamCipher.ReductionUniform
open ReductionPost

open SigabaNeo SigabaNeo.Tape SigabaNeo.Inline Cslib

/-! ### Global quadratic bounds of tape programs -/

section G2

variable {k : ℕ}

/-- **Quadratic time, linear length** for the global bounds of a tape program. -/
def G2 (p : Prog k) (a b : ℕ) : Prop :=
  ∀ L, Prog.timeBound p L ≤ a * (L + 1) ^ 2 ∧ Prog.lenBound p L ≤ b * (L + 1)

theorem G2.seq {p q : Prog k} {a b a' b' : ℕ} (hp : G2 p a b) (hq : G2 q a' b') :
    G2 (.seq p q) (a + a' * (b + 1) ^ 2) (b' * (b + 1)) := by
  intro L
  obtain ⟨h1, h2⟩ := hp L
  obtain ⟨h3, h4⟩ := hq (Prog.lenBound p L)
  have e : Prog.lenBound p L + 1 ≤ (b + 1) * (L + 1) := by nlinarith
  refine ⟨?_, ?_⟩
  · show Prog.timeBound p L + Prog.timeBound q (Prog.lenBound p L) ≤ _
    have : (Prog.lenBound p L + 1) ^ 2 ≤ ((b + 1) * (L + 1)) ^ 2 := Nat.pow_le_pow_left e 2
    have : a' * (Prog.lenBound p L + 1) ^ 2 ≤ a' * ((b + 1) * (L + 1)) ^ 2 :=
      Nat.mul_le_mul_left _ this
    nlinarith
  · show Prog.lenBound q (Prog.lenBound p L) ≤ _
    have := Nat.mul_le_mul_left b' e
    nlinarith

theorem G2.mono {p : Prog k} {a b a' b' : ℕ} (h : G2 p a b) (ha : a ≤ a') (hb : b ≤ b') :
    G2 p a' b' := fun L =>
  ⟨(h L).1.trans (Nat.mul_le_mul_right _ ha), (h L).2.trans (Nat.mul_le_mul_right _ hb)⟩

theorem G2.ifBit {i : Fin k} {p q : Prog k} {a b a' b' : ℕ} (hp : G2 p a b) (hq : G2 q a' b') :
    G2 (.ifBit i p q) (a + a' + 1) (b + b') := by
  intro L
  obtain ⟨h1, h2⟩ := hp L
  obtain ⟨h3, h4⟩ := hq L
  have h5 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_⟩
  · show max _ _ + 1 ≤ _
    have := max_le_add_of_nonneg (Nat.zero_le (Prog.timeBound p L))
      (Nat.zero_le (Prog.timeBound q L))
    nlinarith
  · show max _ _ ≤ _
    have := max_le_add_of_nonneg (Nat.zero_le (Prog.lenBound p L))
      (Nat.zero_le (Prog.lenBound q L))
    nlinarith

theorem G2.map {n : ℕ} (u : Fin n → Fin k) {p : Prog n} {a b : ℕ} (h : G2 p a b) :
    G2 (Prog.map u p) a b := fun L => by
  rw [Prog.timeBound_map u p L, Prog.lenBound_map u p L]
  exact h L

theorem g2_loopFree (p : Prog k) (hp : p.LoopFree) :
    G2 p (Prog.pcount p * (2 * Prog.pcount p + 5)) (Prog.pcount p + 1) := by
  intro L
  have h1 := Prog.timeBound_le_pcount p hp L
  have h2 := Prog.lenBound_le_pcount p hp L
  set P := Prog.pcount p
  refine ⟨h1.trans ?_, h2.trans (by nlinarith)⟩
  have h3 : L + 1 ≤ (L + 1) ^ 2 := by nlinarith
  have : 2 * (L + P) + 5 ≤ (2 * P + 5) * (L + 1) ^ 2 := by nlinarith
  calc P * (2 * (L + P) + 5) ≤ P * ((2 * P + 5) * (L + 1) ^ 2) := Nat.mul_le_mul_left _ this
    _ = _ := by ring

theorem iterate_le_add (f : ℕ → ℕ) (g : ℕ) (hf : ∀ x, f x ≤ x + g) (L : ℕ) :
    ∀ j, f^[j] L ≤ L + g * j
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    have := iterate_le_add f g hf L j
    have := hf (f^[j] L)
    rw [Nat.mul_succ]; omega

/-- **A loop with a loop-free body** has quadratic time and linear length. -/
theorem g2_loop (i : Fin k) (body : Prog k) (hb : body.LoopFree) :
    G2 (.loop i body)
      (2 * (1 + Prog.pcount body) + 6 + Prog.pcount body * (2 * Prog.pcount body + 5) *
        (Prog.pcount body + 2)) (Prog.pcount body + 1) := by
  intro L
  set P := Prog.pcount body
  have hl : ∀ x, Prog.lenBound body x ≤ x + P := Prog.lenBound_le_pcount body hb
  have ht : ∀ x, Prog.timeBound body x ≤ P * (2 * (x + P) + 5) := Prog.timeBound_le_pcount body hb
  have hit : ∀ j, j ≤ L → (Prog.lenBound body)^[j] L ≤ L + P * L := fun j hj =>
    (iterate_le_add _ P hl L j).trans (by have := Nat.mul_le_mul_left P hj; omega)
  refine ⟨?_, ?_⟩
  · show L * ((Finset.range L).sup (fun j => Prog.roundTime (Prog.timeBound body)
      ((Prog.lenBound body)^[j] L)) + 1) + 2 ≤ _
    have hR : (Finset.range L).sup (fun j => Prog.roundTime (Prog.timeBound body)
        ((Prog.lenBound body)^[j] L)) ≤
        2 * (L + P * L) + 3 + P * (2 * (L + P * L + P) + 5) := by
      refine Finset.sup_le fun j hj => ?_
      have hj' := hit j (Finset.mem_range.mp hj).le
      unfold Prog.roundTime
      have := ht ((Prog.lenBound body)^[j] L)
      have : P * (2 * ((Prog.lenBound body)^[j] L + P) + 5) ≤ P * (2 * (L + P * L + P) + 5) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have h2 : L * (2 * (L + P * L) + 3 + P * (2 * (L + P * L + P) + 5) + 1) + 2 ≤
        (2 * (1 + P) + 6 + P * (2 * P + 5) * (P + 2)) * (L + 1) ^ 2 := by
      have e1 : P * (2 * (L + P * L + P) + 5) ≤ P * (2 * P + 5) * (P + 2) * (L + 1) := by
        have : 2 * (L + P * L + P) + 5 ≤ (2 * P + 5) * (P + 2) * (L + 1) := by nlinarith
        calc P * (2 * (L + P * L + P) + 5) ≤ P * ((2 * P + 5) * (P + 2) * (L + 1)) :=
              Nat.mul_le_mul_left _ this
          _ = _ := by ring
      have e2 : L * (P * (2 * (L + P * L + P) + 5)) ≤ L * (P * (2 * P + 5) * (P + 2) * (L + 1)) :=
        Nat.mul_le_mul_left _ e1
      nlinarith
    calc _ ≤ L * (2 * (L + P * L) + 3 + P * (2 * (L + P * L + P) + 5) + 1) + 2 := by
          have := Nat.mul_le_mul_left L (Nat.add_le_add_right hR 1); omega
      _ ≤ _ := h2
  · show Prog.iterMax (Prog.lenBound body) L ≤ _
    refine Finset.sup_le fun j hj => ?_
    have := hit j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    nlinarith

/-! ### Existential forms, for assembling fixed programs -/

theorem ex_prim (q : Prim k) : ∃ a b, G2 (.prim q) a b := ⟨_, _, g2_loopFree _ trivial⟩

theorem ex_seq {p q : Prog k} (hp : ∃ a b, G2 p a b) (hq : ∃ a b, G2 q a b) :
    ∃ a b, G2 (.seq p q) a b := by
  obtain ⟨a, b, h⟩ := hp; obtain ⟨a', b', h'⟩ := hq; exact ⟨_, _, h.seq h'⟩

theorem ex_ifBit {i : Fin k} {p q : Prog k} (hp : ∃ a b, G2 p a b) (hq : ∃ a b, G2 q a b) :
    ∃ a b, G2 (.ifBit i p q) a b := by
  obtain ⟨a, b, h⟩ := hp; obtain ⟨a', b', h'⟩ := hq; exact ⟨_, _, h.ifBit h'⟩

theorem ex_map {n : ℕ} (u : Fin n → Fin k) {p : Prog n} (hp : ∃ a b, G2 p a b) :
    ∃ a b, G2 (Prog.map u p) a b := by
  obtain ⟨a, b, h⟩ := hp; exact ⟨_, _, h.map u⟩

theorem ex_loop (i : Fin k) (body : Prog k) (hb : body.LoopFree) :
    ∃ a b, G2 (.loop i body) a b := ⟨_, _, g2_loop i body hb⟩

end G2

/-! ### The fixed part of the handler -/

theorem ex_unfrP : ∃ a b, G2 Prog.unfrP a b := by
  unfold Prog.unfrP
  refine ex_seq (ex_prim _) (ex_seq (ex_loop _ _ ?_) (ex_prim _))
  simp [Prog.unfrBody, Prog.LoopFree]

theorem ex_fapP (r a : Fin 15) : ∃ x y, G2 (Handler.fapP r a) x y := by
  simp only [Handler.fapP, XProg.frameApP, XProg.forN, XProg.flat]
  refine ex_seq (ex_prim _) (ex_seq (ex_seq (ex_prim _) (ex_loop _ _ ?_))
    (ex_seq (ex_prim _) (ex_prim _)))
  simp [Prog.LoopFree]

theorem ex_parseP (src dst : Fin 15) : ∃ a b, G2 (Handler.parseP src dst) a b :=
  ex_seq (ex_map _ ex_unfrP) (ex_seq (ex_prim _) (ex_prim _))

theorem ex_clearsP (i : Fin 15) : ∀ js, ∃ a b, G2 (Handler.clearsP i js) a b
  | [] => ex_prim _
  | j :: js => ex_seq (ex_prim _) (ex_clearsP j js)

theorem ex_restP (b : Bool) : ∃ x y, G2 (Handler.restP b) x y := by
  unfold Handler.restP Handler.frontP Handler.ansP Handler.skipP Handler.cleanP
  refine ex_seq ?_ (ex_seq (ex_ifBit (ex_ifBit ?_ (ex_prim _)) (ex_prim _)) (ex_clearsP _ _))
  · refine ex_seq (ex_prim _) (ex_seq (ex_parseP _ _) (ex_seq (ex_parseP _ _) (ex_seq (ex_fapP _ _)
      (ex_seq (ex_fapP _ _) (ex_seq (ex_prim _) (ex_seq (ex_prim _) (ex_seq (ex_prim _)
      (ex_seq (ex_prim _) (ex_seq (ex_prim _) (ex_prim _))))))))))
  · exact ex_seq (ex_parseP _ _) (ex_seq (ex_parseP _ _) (ex_seq (ex_prim _) (ex_prim _)))

/-- The quadratic constant of the fixed program `restP` (both bits). -/
noncomputable def restA : ℕ :=
  Classical.choose (ex_restP false) + Classical.choose (ex_restP true)

theorem timeBoundT_restP_le (b : Bool) (M : ℕ) :
    Prog.timeBoundT (Handler.restP b) (fun _ => M) ≤ restA * (M + 1) ^ 2 := by
  have hT := Prog.timeBoundT_const_le (Handler.restP b) M
  have key : ∀ c, (∃ y, G2 (Handler.restP c) (Classical.choose (ex_restP c)) y) :=
    fun c => Classical.choose_spec (ex_restP c)
  obtain ⟨y, hy⟩ := key b
  refine hT.trans ((hy M).1.trans (Nat.mul_le_mul_right _ ?_))
  unfold restA
  cases b <;> omega

/-! ### The constant part of the handler's halting bound -/

theorem hA_le (N S : ℕ) (b : Bool) :
    Handler.hA N S b ≤ (restA + 120) * (N + S + 1) ^ 2 := by
  have h := timeBoundT_restP_le b (N + S)
  unfold Handler.hA
  generalize Prog.timeBoundT (Handler.restP b) (fun _ => N + S) = T at h ⊢
  have hX : N ≤ N + S + 1 := by omega
  have hY : S ≤ N + S + 1 := by omega
  have h1 : 1 ≤ N + S + 1 := by omega
  generalize N + S + 1 = X at *
  have h2 : N * N ≤ X * X := Nat.mul_le_mul hX hX
  have h3 : X ≤ X ^ 2 := by nlinarith
  have e : (2 * N + 1) * (2 * N + 7) = 4 * (N * N) + 16 * N + 7 := by ring
  rw [e]
  have : restA * X ^ 2 + 120 * X ^ 2 = (restA + 120) * X ^ 2 := by ring
  nlinarith

/-! ### The number of states of the handler program -/

theorem size_prim_le {k : ℕ} (q : Prim k) : (Prog.prim q).size ≤ 60 := by
  have := Prog.pad_le' q
  show (3 + 2 * q.pad) * 12 ≤ 60
  omega

theorem size_tailsP_le {k : ℕ} (i : Fin k) : ∀ n, (Prog.tailsP i n).size ≤ 60 * (n + 1)
  | 0 => size_prim_le _
  | n + 1 => by
    have h1 := size_prim_le (k := k) (.tail i)
    have h2 := size_tailsP_le i n
    show (Prog.prim _).size + (Prog.tailsP i n).size ≤ _
    omega

theorem size_copyN_le : ∀ n, (Handler.copyN n).size ≤ 120 * n + 60
  | 0 => size_prim_le _
  | n + 1 => by
    have h1 := size_prim_le (k := 5) (.pop 1 2)
    have h2 := size_prim_le (k := 5) (.snocHead 3 2)
    have h3 := size_copyN_le n
    show (Prog.prim _).size + ((Prog.prim _).size + (Handler.copyN n).size) ≤ _
    omega

/-- The number of states of the fixed program `restP` (both bits). -/
def restS : ℕ := (Handler.restP false).size + (Handler.restP true).size

theorem size_handlerP_le (N : ℕ) (b : Bool) :
    (Handler.handlerP N b).size ≤ 200 * (N + 1) + 1000 + restS := by
  have hr : (Handler.restP b).size ≤ restS := by unfold restS; cases b <;> omega
  have ht := size_tailsP_le (k := 3) 2 N
  have hc := size_copyN_le N
  simp only [Handler.handlerP, XProg.size, Prog.leP, Handler.copyP, Prog.size]
  have := size_prim_le (k := 3) (.clear 1)
  have := size_prim_le (k := 3) (.copy 2 0)
  have := size_prim_le (k := 3) (.snoc 1 true)
  have := size_prim_le (k := 3) (.copy 1 1)
  have := size_prim_le (k := 3) (.clear 2)
  have := size_prim_le (k := 5) (.clear 4)
  have := size_prim_le (k := 5) (.copy 1 0)
  have := size_prim_le (k := 5) (.clear 1)
  have := size_prim_le (k := 5) (.clear 2)
  have := size_prim_le (k := 20) (.clear 17)
  have := size_prim_le (k := 20) (.clear 16)
  simp only [Prog.size] at *
  omega

/-! ### The parameter words -/

theorem len_three (a b c : List Bool) :
    (encodeTuple [a, b, c]).length = 2 * a.length + 2 * b.length + 2 * c.length + 3 := by
  simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append, Prog.length_frame,
    List.length_nil]
  ring

theorem length_encodeTuple_le (B : ℕ) : ∀ xs : List (List Bool), (∀ x ∈ xs, x.length ≤ B) →
    (encodeTuple xs).length ≤ xs.length * (2 * B + 1)
  | [], _ => by simp [Prog.encodeTuple_nil]
  | x :: xs, h => by
    rw [Prog.encodeTuple_cons, List.length_append, Prog.length_frame, List.length_cons]
    have h1 := h x (by simp)
    have h2 := length_encodeTuple_le B xs (fun y hy => h y (by simp [hy]))
    nlinarith

theorem length_encFinset_range_le (L : ℕ) :
    (encFinset (Finset.range (L + 1))).length ≤ (L + 1) * (2 * L + 1) := by
  unfold encFinset
  have h := length_encodeTuple_le L (((Finset.range (L + 1)).sort (· ≤ ·)).map unary) (by
    intro x hx
    simp only [List.mem_map, Finset.mem_sort, Finset.mem_range] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    simp only [unary, List.length_replicate]; omega)
  simpa [Finset.length_sort] using h

theorem length_cipherPw_le (secBits seedLen outLen : ℕ) :
    (Cipher.paramsWord (params secBits seedLen outLen)).length ≤
      5 * (secBits + seedLen + outLen + 1) ^ 2 := by
  have h := length_encFinset_range_le outLen
  simp only [Cipher.paramsWord, params, len_three, unary, List.length_replicate]
  nlinarith

theorem stBound_eq (secBits' seedLen outLen : ℕ) :
    stBound (prgParams secBits' seedLen outLen) = 4 * secBits' + 4 * seedLen + 6 * outLen + 8 := by
  simp only [stBound, length_challengeWord, PRG.paramsWord, prgParams, len_three,
    unary, List.length_replicate]
  ring

/-! ### The uniform bound -/

/-- The linear constant of the state count `Z` of the inlined handler. -/
def zC : ℕ := 2010 + restS

/-- The quadratic constant of `linDescFactor` of the handler routines. -/
def linK : ℕ := 360 * 3 ^ 21 * (zC + 4) * (zC + 98)

/-- The constant of the factor of the inlined machine (degree `6`). -/
noncomputable def inlK : ℕ := 560 * linK + 338 * (restA + 120) + 124

/-- The shape of the constant of the reduction factor, in the post-processor's description length
`D` and the constant `I` of the inlined machine. -/
def redKf (D I : ℕ) : ℕ := (498960 * D + 11) * I + 1400

/-- **The constant of the reduction factor**: a fixed number, independent of every parameter.
(It is stated through `redKf` so that no kernel check ever evaluates the numeral `postDescLen`.) -/
noncomputable def redK : ℕ := redKf postDescLen inlK

theorem redK_eq : redK = redKf postDescLen inlK := rfl

/-- **The degree of the reduction factor** in `X = λ + λ' + ℓ + L + 1`. -/
def redD : ℕ := 6

theorem size_le_self (n : ℕ) : Nat.size n ≤ n :=
  Nat.size_le.mpr (Nat.lt_two_pow_self)

theorem pow_mono_X {X : ℕ} (hX : 1 ≤ X) {i j : ℕ} (h : i ≤ j) : X ^ i ≤ X ^ j :=
  Nat.pow_le_pow_right hX h

variable (secBits secBits' seedLen outLen : ℕ)

theorem linDescFactor_le (b : Bool) :
    linDescFactor ((handlerKit secBits secBits' seedLen outLen).H b) ≤
      linK * (secBits + secBits' + seedLen + outLen + 1) ^ 2 := by
  set X := secBits + secBits' + seedLen + outLen + 1
  have hX : 1 ≤ X := by omega
  have hs := size_handlerP_le (Handler.guard outLen) b
  have hst : ∀ o, ((handlerKit secBits secBits' seedLen outLen).H b o).states =
      (Handler.handlerP (Handler.guard outLen) b).size := fun o =>
    XProg.card_state (Handler.handlerP (Handler.guard outLen) b)
  unfold linDescFactor
  simp only [hst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
  set Z := 1 + (9 + (Handler.handlerP (Handler.guard outLen) b).size)
  have hZ : Z ≤ zC * X := by
    have : Handler.guard outLen ≤ 4 * X := by unfold Handler.guard; omega
    unfold zC; simp only [Z]; nlinarith
  have hsz := size_le_self Z
  have h1 : Z + 4 ≤ (zC + 4) * X := by nlinarith
  have h2 : 4 * (2 * 1 + 2 + 17) + 14 + Nat.size Z ≤ (zC + 98) * X := by nlinarith
  calc 360 * 3 ^ (2 * 1 + 2 + 17) * (Z + 4) * (4 * (2 * 1 + 2 + 17) + 14 + Nat.size Z)
      ≤ 360 * 3 ^ 21 * ((zC + 4) * X) * ((zC + 98) * X) := by gcongr
    _ = _ := by unfold linK; ring

theorem fixFactor_le :
    SigabaNeo.fixFactor (Cipher.paramsWord (params secBits seedLen outLen)).length ≤
      56 * (secBits + secBits' + seedLen + outLen + 1) ^ 4 := by
  set X := secBits + secBits' + seedLen + outLen + 1
  have hX : 1 ≤ X := by omega
  have hw := length_cipherPw_le secBits seedLen outLen
  have hw' : (Cipher.paramsWord (params secBits seedLen outLen)).length ≤ 5 * X ^ 2 :=
    hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  generalize (Cipher.paramsWord (params secBits seedLen outLen)).length = w at hw'
  unfold SigabaNeo.fixFactor
  have hs := size_le_self (w + 2)
  have hX2 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have e1 : w + 2 ≤ 7 * X ^ 2 := by omega
  have e2 : Nat.size (w + 2) + 1 ≤ 8 * X ^ 2 := by omega
  calc (w + 2) * (Nat.size (w + 2) + 1) ≤ (7 * X ^ 2) * (8 * X ^ 2) := Nat.mul_le_mul e1 e2
    _ = 56 * X ^ 4 := by ring

theorem inlFactor_le (b : Bool) :
    inlFactor (handlerKit secBits secBits' seedLen outLen) b ≤
      inlK * (secBits + secBits' + seedLen + outLen + 1) ^ 6 := by
  have hl := linDescFactor_le secBits secBits' seedLen outLen b
  have hf := fixFactor_le secBits secBits' seedLen outLen
  have hS := stBound_eq secBits' seedLen outLen
  set X := secBits + secBits' + seedLen + outLen + 1 with hXd
  have hX : 1 ≤ X := by omega
  have hq0 : (handlerKit secBits secBits' seedLen outLen).q₀ ≤ 338 * (restA + 120) * X ^ 2 := by
    show Handler.kitQ₀ secBits' seedLen outLen ≤ _
    unfold Handler.kitQ₀
    have hN : Handler.guard outLen + stBound (prgParams secBits' seedLen outLen) + 1 ≤ 13 * X := by
      unfold Handler.guard; omega
    have hp : (Handler.guard outLen + stBound (prgParams secBits' seedLen outLen) + 1) ^ 2 ≤
        169 * X ^ 2 := by
      calc _ ≤ (13 * X) ^ 2 := Nat.pow_le_pow_left hN 2
        _ = 169 * X ^ 2 := by ring
    have a1 := hA_le (Handler.guard outLen) (stBound (prgParams secBits' seedLen outLen)) false
    have a2 := hA_le (Handler.guard outLen) (stBound (prgParams secBits' seedLen outLen)) true
    calc _ ≤ (restA + 120) * (Handler.guard outLen + stBound (prgParams secBits' seedLen outLen)
            + 1) ^ 2 + (restA + 120) * (Handler.guard outLen +
            stBound (prgParams secBits' seedLen outLen) + 1) ^ 2 := Nat.add_le_add a1 a2
      _ ≤ (restA + 120) * (169 * X ^ 2) + (restA + 120) * (169 * X ^ 2) := by gcongr <;> exact hp
      _ = 338 * (restA + 120) * X ^ 2 := by ring
  have hq1 : (handlerKit secBits secBits' seedLen outLen).q₁ ≤ 48 * X := by
    show Handler.kitQ₁ outLen ≤ _
    unfold Handler.kitQ₁ Handler.guard; omega
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have h26 : X ^ 2 ≤ X ^ 6 := pow_mono_X hX (by norm_num)
  have h46 : X ^ 4 ≤ X ^ 6 := pow_mono_X hX (by norm_num)
  have hlf : linDescFactor ((handlerKit secBits secBits' seedLen outLen).H b) *
      SigabaNeo.fixFactor (Cipher.paramsWord (params secBits seedLen outLen)).length ≤
      56 * linK * X ^ 6 := by
    calc _ ≤ (linK * X ^ 2) * (56 * X ^ 4) := Nat.mul_le_mul hl hf
      _ = 56 * linK * X ^ 6 := by ring
  unfold inlFactor initFactorP initFactor
  have ho : (prgParams secBits' seedLen outLen).outLen = outLen := rfl
  rw [ho]
  have e3 : 10 * (56 * linK * X ^ 6) = 560 * linK * X ^ 6 := by ring
  have hlin : 10 * linDescFactor ((handlerKit secBits secBits' seedLen outLen).H b) *
      SigabaNeo.fixFactor (Cipher.paramsWord (params secBits seedLen outLen)).length ≤
      560 * linK * X ^ 6 := by
    rw [Nat.mul_assoc]; omega
  have hrest : (handlerKit secBits secBits' seedLen outLen).q₀ +
      (handlerKit secBits secBits' seedLen outLen).q₁ * 1 + 2 * outLen + 4 * 1 + 17 +
      4 * stBound (prgParams secBits' seedLen outLen) + 21 ≤ (338 * (restA + 120) + 124) * X ^ 2 := by
    have : outLen ≤ X := by omega
    have : stBound (prgParams secBits' seedLen outLen) ≤ 8 * X := by omega
    have e : (338 * (restA + 120) + 124) * X ^ 2 = 338 * (restA + 120) * X ^ 2 + 124 * X ^ 2 := by
      ring
    have : 124 * X ≤ 124 * X ^ 2 := Nat.mul_le_mul_left _ hX2
    omega
  have : (338 * (restA + 120) + 124) * X ^ 2 ≤ (338 * (restA + 120) + 124) * X ^ 6 :=
    Nat.mul_le_mul_left _ h26
  have e4 : inlK * X ^ 6 = 560 * linK * X ^ 6 + (338 * (restA + 120) + 124) * X ^ 6 := by
    unfold inlK; ring
  omega

theorem redFactor_arith (D F S I X : ℕ) (hX : 1 ≤ X) (hSX : S ≤ 8 * X) (hi : F ≤ I * X ^ 6) :
    498960 * D * F + 11 * F + 36 + (10 + 700 + 36 * (2 + 2 * S)) ≤ redKf D I * X ^ 6 := by
  have h16 : X ≤ X ^ 6 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 6 := Nat.pow_le_pow_right hX (by norm_num)
  have a1 : 498960 * D * F ≤ 498960 * D * (I * X ^ 6) := Nat.mul_le_mul_left _ hi
  have e : redKf D I * X ^ 6 = 498960 * D * (I * X ^ 6) + 11 * (I * X ^ 6) + 1400 * X ^ 6 := by
    unfold redKf; ring
  rw [e]
  have : 1400 * X ≤ 1400 * X ^ 6 := Nat.mul_le_mul_left _ h16
  omega

/-- **The uniform bound on the reduction factor**: for all parameters and both bits,
`redFactor (handlerKit λ λ' ℓ L) postKit b ≤ redK · (λ + λ' + ℓ + L + 1)^6`. -/
theorem redFactor_handlerKit_le (b : Bool) :
    redFactor (handlerKit secBits secBits' seedLen outLen) postKit b ≤
      redK * (secBits + secBits' + seedLen + outLen + 1) ^ redD := by
  have hi := inlFactor_le secBits secBits' seedLen outLen b
  have hS := stBound_eq secBits' seedLen outLen
  unfold redFactor
  have hD : postKit.D = postDescLen := rfl
  have hc0 : postKit.c₀ = 700 := rfl
  have hc1 : postKit.c₁ = 36 := rfl
  rw [hD, hc0, hc1, redK_eq, show redD = 6 from rfl]
  exact redFactor_arith _ _ _ _ _ (by omega) (by omega) hi

end Foundations.StreamCipher.ReductionUniform
