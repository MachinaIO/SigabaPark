import Definitions.Def_Foundations_Impl_GGM_RedKits

/-!
# The extraction post-processor of the GGM reduction (an `ExtractKit`)

The core's inlined machine for reductions (`Machine.inlineOracleInit`) outputs
`pairOut o u = o ++ false :: true :: dbl u` (`o` the output of the adversary, `u` the final handler
state). The GGM reduction (`Def_Foundations_Impl_GGM_RedKits`) must output `o` itself. This file
builds the machines `extM k` of an `ExtractKit`: one tape program `extProg : Prog 9`, independent of
`k` (so the description length is a constant), run with the clock `extClock k = 200 (k + 10)²`.

## The program

On `w = o ++ a`, `a = false :: true :: dbl u`, the positions are paired from the right:

1. `P := parW w` (`carry parOp`): the parity word (`true, false, …` on the pairs from the right);
2. `Q := pairW w` (`carry pairOp` with `P`): the right bit of each pair copied onto its left bit;
   on `a`, `Q = true :: true :: dbl u`;
3. `E := w == Q` digitwise (`carry eqOp`): on `a`, `E = false :: true :: 1^{2|u|}` (the separator
   is the first unequal pair from the right);
4. `M := carry maskOp E`: from the right, `false` until the first `false` of `E` (included), then
   `true`: `M = 1^{|o|} 0^{|a|}` (`mask_spec`);
5. a loop over a copy of `M`: each `true` of `M` moves the next bit of `w` to the output tape.

`run_extProg`: the output tape holds `o`. `extKit`: the `ExtractKit` with `c₁ = 20000`,
`c₀ = 0` (`extClock k ≤ 20000 (k + 1)²`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.GGMExt

open SigabaNeo SigabaNeo.Tape SigabaNeo.Inline Cslib

/-! ### Straight-line programs and the digit operations of the pairing test

(As in `Def_Foundations_StreamCipher_Post`, which cannot be imported next to
`Def_Foundations_StreamCipher_Machines`.) -/

/-- The parity digit operation: digit `c`, carry `!c` (from the right: the carry is the parity of
the length of the suffix). -/
def parOp : DigitOp := fun _ _ c => (c, !c)

/-- The pairing digit operation, with the parity word as second operand: at a position whose parity
digit is `false` keep the bit and carry it; at a position whose parity digit is `true` write the
carried bit. -/
def pairOp : DigitOp := fun x y c => if y then (c, c) else (x, x)

/-- A straight-line sequence of primitives. -/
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
    all_goals omega

/-! ### Carries with an initial carry -/

/-- `carryOp` with the initial carry `c` (at the right end). -/
def cop (f : DigitOp) (c : Bool) : List Bool → List Bool → Bool × List Bool
  | [], _ => (c, [])
  | x :: xs, ys =>
    ((f x (ys.headD false) (cop f c xs ys.tail).1).2,
      (f x (ys.headD false) (cop f c xs ys.tail).1).1 :: (cop f c xs ys.tail).2)

theorem carryOp_eq_cop (f : DigitOp) : ∀ xs ys : List Bool, carryOp f xs ys = cop f false xs ys
  | [], _ => rfl
  | x :: xs, ys => by simp only [carryOp, cop, carryOp_eq_cop f xs ys.tail]

theorem length_cop (f : DigitOp) (c : Bool) : ∀ xs ys : List Bool, (cop f c xs ys).2.length = xs.length
  | [], _ => rfl
  | x :: xs, ys => by simp [cop, length_cop f c xs ys.tail]

theorem tail_drop' (ys : List Bool) (n : ℕ) : ys.tail.drop n = ys.drop (n + 1) := by
  cases ys <;> simp

theorem cop_append (f : DigitOp) (c : Bool) : ∀ xs zs ys : List Bool,
    cop f c (xs ++ zs) ys =
      ((cop f (cop f c zs (ys.drop xs.length)).1 xs ys).1,
        (cop f (cop f c zs (ys.drop xs.length)).1 xs ys).2 ++ (cop f c zs (ys.drop xs.length)).2)
  | [], zs, ys => by simp [cop]
  | x :: xs, zs, ys => by
    simp only [List.cons_append, cop, List.length_cons]
    rw [cop_append f c xs zs ys.tail, tail_drop']

/-! ### The digit operations -/

/-- Digitwise equality. -/
def eqOp : DigitOp := fun x y c => (x == y, c)

/-- The mask: `false` (and the carry kept `false`) while the digits are `true`, the carry set at
the first `false` digit, `true` from then on. -/
def maskOp : DigitOp := fun x _ c => if c then (true, true) else if x then (false, false) else (false, true)

/-- The alternating word `(true, false)^k`. -/
def altW : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: altW k

theorem length_altW : ∀ k, (altW k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp [altW, length_altW k]; ring

theorem length_dbl (u : List Bool) : (dbl u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [dbl] at ih ⊢; omega

theorem dbl_cons (b : Bool) (u : List Bool) : dbl (b :: u) = b :: b :: dbl u := rfl

theorem cop_parOp : ∀ (n : ℕ) (l ys : List Bool), l.length = 2 * n →
    cop parOp false l ys = (false, altW n)
  | 0, l, ys, h => by
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst hl; rfl
  | n + 1, l, ys, h => by
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp at h
    · simp at h; omega
    · simp only [List.length_cons] at h
      simp only [cop, cop_parOp n l ys.tail.tail (by omega), parOp, altW]
      rfl

theorem cop_pairOp_dbl : ∀ (u : List Bool),
    (cop pairOp false (dbl u) (altW u.length)).2 = dbl u
  | [] => rfl
  | b :: u => by
    simp only [dbl_cons, cop, List.length_cons, altW, List.tail_cons, List.headD_cons]
    rw [cop_pairOp_dbl u]
    simp [pairOp]

theorem cop_pairOp_a (u : List Bool) :
    (cop pairOp false (false :: true :: dbl u) (altW (u.length + 1))).2 = true :: true :: dbl u := by
  simp only [cop, altW, List.tail_cons, List.headD_cons]
  rw [cop_pairOp_dbl u]
  simp [pairOp]

theorem cop_eqOp_dbl (c : Bool) : ∀ (u : List Bool),
    cop eqOp c (dbl u) (dbl u) = (c, List.replicate (2 * u.length) true)
  | [] => rfl
  | b :: u => by
    simp only [dbl_cons, cop, List.tail_cons, List.headD_cons, cop_eqOp_dbl c u, eqOp,
      List.length_cons]
    simp [show 2 * (u.length + 1) = 2 * u.length + 1 + 1 by ring, List.replicate_succ]

theorem cop_maskOp_true (ys : List Bool) : ∀ xs : List Bool,
    cop maskOp true xs ys = (true, List.replicate xs.length true) := by
  intro xs
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => simp [cop, ih, maskOp, List.replicate_succ]

theorem cop_maskOp_rep (ys : List Bool) : ∀ m : ℕ,
    cop maskOp false (List.replicate m true) ys = (false, List.replicate m false) := by
  intro m
  induction m generalizing ys with
  | zero => rfl
  | succ m ih => simp [cop, ih, maskOp, List.replicate_succ]

/-- **The mask** of `o ++ false :: true :: dbl u`: `1^{|o|} 0^{2|u| + 2}`. -/
theorem mask_spec (o u : List Bool) :
    let w := o ++ false :: true :: dbl u
    let P := (cop parOp false w w).2
    let Q := (cop pairOp false w P).2
    let E := (cop eqOp false w Q).2
    (cop maskOp false E E).2 =
      List.replicate o.length true ++ List.replicate (2 * u.length + 2) false := by
  intro w P Q E
  set a := false :: true :: dbl u with ha
  have hal : a.length = 2 * (u.length + 1) := by simp [ha, length_dbl]; ring
  have hw : w = o ++ a := rfl
  have hP : P = (cop parOp false o w).2 ++ altW (u.length + 1) := by
    show (cop parOp false (o ++ a) w).2 = _
    rw [cop_append, cop_parOp (u.length + 1) a _ hal]
  have hQ : ∃ Qo : List Bool, Qo.length = o.length ∧ Q = Qo ++ true :: true :: dbl u := by
    refine ⟨(cop pairOp (cop pairOp false a (P.drop o.length)).1 o P).2, length_cop _ _ _ _, ?_⟩
    show (cop pairOp false (o ++ a) P).2 = _
    rw [cop_append]
    dsimp only
    congr 1
    rw [hP, List.drop_left' (length_cop _ _ _ _)]
    exact cop_pairOp_a u
  obtain ⟨Qo, hQo, hQ⟩ := hQ
  have hE : ∃ Eo : List Bool, Eo.length = o.length ∧
      E = Eo ++ false :: true :: List.replicate (2 * u.length) true := by
    refine ⟨(cop eqOp (cop eqOp false a (Q.drop o.length)).1 o Q).2, length_cop _ _ _ _, ?_⟩
    show (cop eqOp false (o ++ a) Q).2 = _
    rw [cop_append]
    dsimp only
    congr 1
    rw [hQ, List.drop_left' hQo, ha]
    simp [cop, cop_eqOp_dbl, eqOp]
  obtain ⟨Eo, hEo, hE⟩ := hE
  rw [hE, cop_append]
  have hMa : ∀ ys : List Bool,
      cop maskOp false (false :: true :: List.replicate (2 * u.length) true) ys =
        (true, List.replicate (2 * u.length + 2) false) := by
    intro ys
    simp only [cop, cop_maskOp_rep, maskOp]
    simp [List.replicate_succ]
  rw [hMa, cop_maskOp_true, hEo]

/-! ### The program -/

/-- The straight-line part: `P`, `Q`, `E`, the mask on tape `3`, copied to tapes `4` and `5`. -/
def preP : Prog 9 :=
  primsP (.copy 1 0) [.carry parOp 1 0, .copy 2 0, .carry pairOp 2 1, .copy 3 0,
    .carry eqOp 3 2, .carry maskOp 3 3, .copy 4 3, .copy 5 3]

/-- The body of the loop: pop the next mask bit; on `true`, move the next input bit to the
output. -/
def bodyP : Prog 9 :=
  .seq (.prim (.pop 5 6)) (.ifBit 6 (.seq (.prim (.pop 0 7)) (.prim (.snocHead 8 7)))
    (.prim (.clear 7)))

/-- **The extraction program.** -/
def extProg : Prog 9 := .seq preP (.loop 4 bodyP)

theorem extProg_coinFree : (XProg.prog extProg : XProg 9).CoinFree := by
  show (Prog.seq preP (.loop 4 bodyP)).coinFreeB = true
  simp [Prog.coinFreeB, preP, primsP_coinFree, bodyP]

theorem extProg_wf : (XProg.prog extProg : XProg 9).WF := by
  show Prog.WF (Prog.seq preP (.loop 4 bodyP))
  refine ⟨primsP_wf _ _, ?_⟩
  refine ⟨?_, ?_⟩
  · simp [bodyP, Prog.WF]
  · simp [bodyP, Prog.Preserves, Prim.writes]

/-- The store after the straight-line part. -/
theorem preP_run (o u : List Bool) :
    let s := Prog.run preP (inputStore 0 (pairOut o u))
    s 0 = pairOut o u ∧
      s 4 = List.replicate o.length true ++ List.replicate (2 * u.length + 2) false ∧
      s 5 = List.replicate o.length true ++ List.replicate (2 * u.length + 2) false ∧ s 8 = [] := by
  have hm := mask_spec o u
  simp only at hm
  have hw : pairOut o u = o ++ false :: true :: dbl u := rfl
  simp only [preP, primsP_run, List.foldl_cons, List.foldl_nil]
  rw [hw]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Prim.apply, inputStore, Function.update_apply, Fin.isValue, Fin.reduceEq,
      ite_false, ite_true, carryOp_eq_cop] <;> first | exact hm | rfl | skip

/-- One round of the loop. -/
def stepL (t : Store 9) : Store 9 := Prog.run bodyP (tailAt 4 t)

/-- The invariant after `j` rounds. -/
def InvL (o M w : List Bool) (j : ℕ) (t : Store 9) : Prop :=
  t 0 = w.drop (min j o.length) ∧ t 4 = M.drop j ∧ t 5 = M.drop j ∧
    t 8 = o.take (min j o.length)

theorem take_succ' (o a : List Bool) (j : ℕ) (hj : j < o.length) :
    o.take j ++ ((o ++ a).drop j).take 1 = o.take (j + 1) := by
  have h : (o ++ a).drop j = o[j] :: (o ++ a).drop (j + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp [List.getElem_append_left hj]
  rw [h, show List.take 1 (o[j] :: List.drop (j + 1) (o ++ a)) = [o[j]] from rfl,
    List.take_add_one, List.getElem?_eq_getElem hj]
  rfl

theorem stepL_inv (o a : List Bool) (j : ℕ)
    (hj : j < o.length + a.length) (t : Store 9)
    (ht : InvL o (List.replicate o.length true ++ List.replicate a.length false) (o ++ a) j t) :
    InvL o (List.replicate o.length true ++ List.replicate a.length false) (o ++ a) (j + 1)
      (stepL t) := by
  obtain ⟨h0, h4, h5, h8⟩ := ht
  set M := List.replicate o.length true ++ List.replicate a.length false
  have hML : M.length = o.length + a.length := by simp [M]
  have hd5 : (M.drop j).head? = some (decide (j < o.length)) := by
    rw [List.head?_drop, List.getElem?_eq_getElem (by omega)]
    simp only [Option.some.injEq, M]
    by_cases hjo : j < o.length
    · rw [List.getElem_append_left (by simpa using hjo)]; simp [hjo]
    · rw [List.getElem_append_right (by simp; omega)]; simp [hjo]
  unfold stepL bodyP
  simp only [Prog.run_seq, Prog.run_prim, Prog.run_ifBit]
  have e5 : (Prim.apply (.pop 5 6) (tailAt 4 t)) 5 = M.drop (j + 1) := by
    simp [Prim.apply, tailAt, Function.update_apply, h5, List.tail_drop]
  have e6 : (Prim.apply (.pop 5 6) (tailAt 4 t)) 6 = (M.drop j).take 1 := by
    simp [Prim.apply, tailAt, Function.update_apply, h5]
  have e4 : (Prim.apply (.pop 5 6) (tailAt 4 t)) 4 = M.drop (j + 1) := by
    simp [Prim.apply, tailAt, Function.update_apply, h4, List.tail_drop]
  have e0 : (Prim.apply (.pop 5 6) (tailAt 4 t)) 0 = (o ++ a).drop (min j o.length) := by
    simp [Prim.apply, tailAt, Function.update_apply, h0]
  have e8 : (Prim.apply (.pop 5 6) (tailAt 4 t)) 8 = o.take (min j o.length) := by
    simp [Prim.apply, tailAt, Function.update_apply, h8]
  generalize Prim.apply (.pop 5 6) (tailAt 4 t) = s at e0 e4 e5 e6 e8
  have hhd : hd (s 6) = decide (j < o.length) := by
    rw [e6]
    rcases hM : M.drop j with _ | ⟨b, l⟩
    · rw [hM] at hd5; simp at hd5
    · rw [hM] at hd5; simp at hd5; simp [hd, hd5]
  rw [hhd]
  by_cases hjo : j < o.length
  · rw [if_pos (by simp [hjo])]
    have hmin : min j o.length = j := by omega
    have hmin' : min (j + 1) o.length = j + 1 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Prim.apply, Function.update_apply, Fin.isValue, Fin.reduceEq, ite_false, ite_true]
    · rw [e0, hmin, hmin', List.tail_drop]
    · exact e4
    · exact e5
    · rw [e8, e0, hmin, hmin', List.take_take, Nat.min_self]
      exact take_succ' o a j hjo
  · rw [if_neg (by simp [hjo])]
    have hmin : min j o.length = o.length := by omega
    have hmin' : min (j + 1) o.length = o.length := by omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Prim.apply, Function.update_apply, Fin.isValue, Fin.reduceEq, ite_false, ite_true]
    · rw [e0, hmin, hmin']
    · exact e4
    · exact e5
    · rw [e8, hmin, hmin']

theorem iter_inv (o a : List Bool) (s : Store 9)
    (hs : InvL o (List.replicate o.length true ++ List.replicate a.length false) (o ++ a) 0 s) :
    ∀ j ≤ o.length + a.length,
      InvL o (List.replicate o.length true ++ List.replicate a.length false) (o ++ a) j
        (stepL^[j] s) := by
  intro j
  induction j with
  | zero => intro _; simpa using hs
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply']
    exact stepL_inv o a j (by omega) _ (ih (by omega))

/-- **The output of the extraction program** on `pairOut o u` is `o`. -/
theorem run_extProg (o u : List Bool) :
    Prog.run extProg (inputStore 0 (pairOut o u)) 8 = o := by
  obtain ⟨h0, h4, h5, h8⟩ := preP_run o u
  simp only [extProg, Prog.run_seq]
  generalize Prog.run preP (inputStore 0 (pairOut o u)) = s at h0 h4 h5 h8
  set a := false :: true :: dbl u with ha
  have hal : a.length = 2 * u.length + 2 := by simp [ha, length_dbl]
  rw [← hal] at h4 h5
  have hw : pairOut o u = o ++ a := by simp [pairOut, ha]
  have hs : InvL o (List.replicate o.length true ++ List.replicate a.length false) (o ++ a) 0 s :=
    ⟨by rw [h0, hw]; simp, by rw [h4]; simp, by rw [h5]; simp, by rw [h8]; simp⟩
  have hlen : (s 4).length = o.length + a.length := by rw [h4]; simp
  show ((fun t => Prog.run bodyP (tailAt 4 t))^[(s 4).length] s) 8 = o
  rw [hlen]
  have := (iter_inv o a s hs (o.length + a.length) le_rfl).2.2.2
  unfold stepL at this
  rw [this]
  simp

/-! ### The machine and its bounds -/

theorem bodyP_ubp (M : ℕ) : Prog.UBP bodyP M (6 * M + 40) (M + 3) := by
  have p := fun (q : Prim 9) (M : ℕ) => Prog.ubp_prim q M
  have h := (p (.pop 5 6) M).seq (Prog.ubp_ifBit (i := 6)
    ((p (.pop 0 7) (M + 1)).seq (p (.snocHead 8 7) (M + 2))) (p (.clear 7) (M + 1)))
  refine h.mono ?_ ?_ <;> (try simp) <;> (try omega)

/-- The clock of the extraction for inputs of at most `k` bits. -/
def extClock (k : ℕ) : ℕ := 200 * ((k + 10) * (k + 10))

theorem extTime_le (k : ℕ) : XProg.totalTimeT (.prog extProg) 0 8 k ≤ extClock k := by
  have h1 := primsP_ubp (.copy 1 0) [.carry parOp 1 0, .copy 2 0, .carry pairOp 2 1, .copy 3 0,
    .carry eqOp 3 2, .carry maskOp 3 3, .copy 4 3, .copy 5 3] k
  have h2 := Prog.ubp_loop (4 : Fin 9) bodyP 3 (fun M => 6 * M + 40) bodyP_ubp (k + 9)
  simp only [List.length_cons, List.length_nil] at h1
  have h := Kit.totalTimeT_le (Kit.xubp_prog (h1.seq h2)) (0 : Fin 9) 8
  refine h.trans ?_
  unfold extClock
  ring_nf
  nlinarith

/-- **The extraction machine** for inputs of at most `k` bits. -/
noncomputable def extM (k : ℕ) : Machine := Kit.machineC (.prog extProg) 0 8 (extClock k)

/-- The description length of the extraction machine. -/
def extDescLen : ℕ :=
  6 * ((XProg.prog extProg : XProg 9).size + 4) * 3 ^ 9 * 3 ^ 0 *
    Machine.entryBits 9 ((XProg.prog extProg : XProg 9).size + 4) 0

theorem run_extM (k : ℕ) (o u : List Bool) (hk : (pairOut o u).length ≤ k) :
    (extM k).run (pairOut o u) = PMF.pure o := by
  rw [extM, Kit.run_machineC (.prog extProg) extProg_wf 0 8 (extTime_le k) _ hk,
    Kit.law_eq_run_flat_of_coinFree (.prog extProg) extProg_coinFree, PMF.pure_map]
  exact congrArg PMF.pure (run_extProg o u)

theorem descLen_extM (k : ℕ) : (extM k).descLen = extDescLen := by
  have h := Kit.cost_machineC (.prog extProg) (0 : Fin 9) 8 (extClock k)
  have ht : (Kit.machineC (.prog extProg) (0 : Fin 9) 8 (extClock k)).time = extClock k := rfl
  unfold Machine.cost at h
  show (Kit.machineC (.prog extProg) (0 : Fin 9) 8 (extClock k)).descLen = extDescLen
  unfold extDescLen
  omega

/-- **The extraction kit** of the GGM reduction. -/
noncomputable def extKit : GGM.ExtractKit where
  M := extM
  c₀ := 0
  c₁ := 20000
  D := extDescLen
  law k o u hk := run_extM k o u hk
  time_le k := by
    show extClock k ≤ _
    unfold extClock
    nlinarith
  descLen_le k := (descLen_extM k).le

end Foundations.GGMExt
