import Definitions.Def_Foundations_StreamCipher_Reduction
import Definitions.Def_Foundations_MachineKit

/-!
# The post-processor of the stream-cipher reduction

The inlined machine of the reduction (`Def_Foundations_StreamCipher_Reduction`) outputs
`pairOut o u = o ++ false :: true :: dbl u`, `o` the output of the adversary and `u` the final
handler state. The PRG adversary must output `[true]` exactly when `o = [true]`, that is (by
`pairOut_injective`) exactly on the words `[true, false, true] ++ dbl u`.

`postProg : Prog 9` decides this with a **fixed** number of primitives (no loop), so that its
running time is linear in the length of its input and its description length is a constant:

1. three `pop`/`snocHead` pairs move the first three bits `w[0 .. 2]` of the input to tape `1`;
   `eq` compares them with the constant `[true, false, true]` (flag on tape `4`);
2. on the rest `a = w[3 ..]`, the digit operation `parOp` (one `carry` primitive, digits computed
   from the right) writes the parity word `P a` (tape `5`): `true, false, true, false, …, false`
   when `|a|` is even, `false, true, …, false` when it is odd;
3. the digit operation `pairOp` with `P a` as the second operand copies every bit at an odd
   position onto the even position before it (`v a`, tape `6`); `eq` compares `v a` with `a`
   (flag on tape `7`): for even `|a|`, `v a = a` iff `a = dbl u` for some `u`;
4. the output tape `8` gets `[true]` iff both flags are up and `|a|` is even (`P a` starts with
   `true`, or `a` is empty).

`postProg_run`: the output is `[true]` iff `∃ u, w = [true, false, true] ++ dbl u`, and `[]`
otherwise. `postKit`: the `PostKit` of `Def_Foundations_StreamCipher_Reduction`, with the machine
`Kit.machineC (.prog postProg) 0 8 (postClock n)`, the clock `postClock n = 64 n + 2000` and the
description length `postDescLen`.
-/

namespace Foundations

open SigabaNeo SigabaNeo.Tape SigabaNeo.Inline Cslib

namespace StreamCipher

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

end StreamCipher

end Foundations
