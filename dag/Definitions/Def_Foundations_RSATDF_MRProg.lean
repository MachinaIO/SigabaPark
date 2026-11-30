import Definitions.Def_Foundations_ModArith
import Definitions.Def_Foundations_RSATDF_MRBasesNZ

/-!
# Miller–Rabin with hard-wired bases as a tape program: `MRBasesNZExist → PrimalityProg`

An explicit coin-free program `primeProg ℓ bl : Prog 47` deciding primality of `ℓ`-bit inputs
with the hard-wired bases `bl` (`run_primeProg`), and its polynomial bounds (`bounds_primeProg`),
which give `primalityProg_of_basesNZ : MRBasesNZExist → PrimalityProg`.

## Registers

The store is a register file `r : Fin 24 → List Bool` on tapes `0 … 23` (`G r`), plus `23` blank
scratch tapes `24 … 46` shared by the placed arithmetic programs of `Def_Foundations_ModArith`
(`powModP`, `mulModP`) and `SigabaNeoStd.Machines.Prog.Words` (`ltP`, `subP`). Every block is
proved in the form `run block (G r) = G (step r)` (`run_cpR`, `run_powR`, `run_eqInto`, …), loops by
`run_loopR` (a register counter, a step commuting with writes to the counter).

## The program

* `pre ℓ bl` (loop-free, `O(ℓ²)` primitives): `M := m 0 0` (`W = ℓ + 2` bits, so `2m ≤ 2^W`),
  `ONE`, `TWO`, `[true]`, `[false]`, `RES := [true]`, the bases (`2ℓ` bits each, concatenated),
  a counter with one bit per base, a `2ℓ`-bit template.
* `main` (fixed, in the `NoGrow` fragment): even `m` → `RES := [m = 2]`; `m = 1` → `[false]`;
  odd `m ≥ 3` → `mr`: `MM1 := m − 1` (`subP`), drop the `s` trailing zeros of `m − 1` (`D := d`,
  `dropStep_iter`), `S` of length `s`, then for each base (`baseBody`): shift its bits into `A`
  (`extStep_iter`), `AR := a mod m` (`mulModP` with `1`), skip if `AR = 0`, otherwise
  `X := AR^d mod m` (`powModP`), `L := [X = 1]`, `s` rounds of `L := L ∨ [X = m − 1]`,
  `X := X² mod m` (`sqStep_iter`), and `RES := [false]` unless `L` (`run_wit`).

The answer is `mainB m bl` (`run_main`), which is `decide (Nat.Prime m)` whenever every odd
composite below `2^ℓ` has a witness in `bl` that is not a multiple of it (`mainB_prime`, using
`RSATDF.mrLiar_of_prime` and `okB_iff`: the computed test is exactly `a ≡ 0 ∨ MRLiar m a`).

## Cost

`timeBound + lenBound + size ≤ (3841 + 32^5 · tbC main + size main) (ℓ + 1)^{10}` for at most
`3ℓ` bases (`bounds_primeProg`): the prefix by its primitive count (`≤ 30 (ℓ + 1)²`), the core by
the `NoGrow` bound `tbC main (L + 1)^5` (`tbD main = 5`) at the prefix's length bound.
-/

namespace Foundations.RSATDF.MRProg

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog Foundations.ModArith

/-! ### Registers -/

/-- The number of registers. -/
abbrev NR : ℕ := 24
/-- The number of tapes: the registers, then `23` scratch tapes. -/
abbrev NT : ℕ := 47

/-- A register file. -/
abbrev Regs := Fin NR → List Bool

/-- The tape of a register. -/
def reg (j : Fin NR) : Fin NT := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by decide)⟩

/-- The store of a register file: the registers on tapes `0 … 23`, blank scratch. -/
def G (r : Regs) : Store NT := fun i => if h : i.val < NR then r ⟨i.val, h⟩ else []

@[simp] theorem G_reg (r : Regs) (j : Fin NR) : G r (reg j) = r j := by
  simp [G, reg]

theorem G_hi (r : Regs) (i : Fin NT) (h : NR ≤ i.val) : G r i = [] := by
  simp only [G]; rw [dif_neg (by omega)]

theorem reg_inj : Function.Injective reg := fun a b h => by
  simp only [reg, Fin.mk.injEq] at h; exact Fin.ext h

theorem update_G (r : Regs) (j : Fin NR) (v : List Bool) :
    Function.update (G r) (reg j) v = G (Function.update r j v) := by
  funext i
  by_cases hi : i.val < NR
  · have hi' : i = reg ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hi', G_reg]
    by_cases hij : (⟨i.val, hi⟩ : Fin NR) = j
    · rw [hij, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h => hij (reg_inj h)), Function.update_of_ne hij, G_reg]
  · have hne : i ≠ reg j := fun h => hi (h ▸ j.isLt)
    rw [Function.update_of_ne hne, G_hi _ _ (by omega), G_hi _ _ (by omega)]

/-! ### Primitives on registers -/

theorem run_cpR (a b : Fin NR) (r : Regs) :
    run (cp (reg a) (reg b)) (G r) = G (Function.update r a (r b)) := by
  rw [run_copy, G_reg, update_G]

theorem run_clrR (a : Fin NR) (r : Regs) :
    run (clr (reg a)) (G r) = G (Function.update r a []) := by
  rw [run_clear, update_G]

theorem run_tailR (a : Fin NR) (r : Regs) :
    run (prim (.tail (reg a))) (G r) = G (Function.update r a (r a).tail) := by
  rw [run_tail, G_reg, update_G]

theorem run_ppR (a b : Fin NR) (r : Regs) :
    run (pp (reg a) (reg b)) (G r) =
      G (Function.update (Function.update r a (r a).tail) b ((r a).take 1)) := by
  rw [run_pop, G_reg, update_G, update_G]

theorem run_pushR (a f : Fin NR) (r : Regs) :
    run (push (reg a) (reg f)) (G r) = G (Function.update r a ((r a ++ [hd (r f)]).tail)) := by
  rw [run_push, G_reg, G_reg, update_G]

theorem run_nopR (a : Fin NR) (r : Regs) : run (nop (reg a)) (G r) = G r := run_nop _ _

theorem run_ifBitR (c : Fin NR) (p q : Prog NT) (r : Regs) :
    run (ifBit (reg c) p q) (G r) = if hd (r c) = true then run p (G r) else run q (G r) := by
  rw [run_ifBit, G_reg]

/-- **Loops on registers.** If the body maps `G r` to `G (step r)` whenever `I r`, never touches
the counter `c` (`step` commutes with writing `c`), and `I` does not read `c`, then the loop runs
`step` once per bit of the counter and leaves it blank. -/
theorem run_loopR (c : Fin NR) (body : Prog NT) (step : Regs → Regs) (I : Regs → Prop)
    (hstep : ∀ r, I r → run body (G r) = G (step r))
    (hc : ∀ r w, step (Function.update r c w) = Function.update (step r) c w)
    (hIc : ∀ r w, I r → I (Function.update r c w))
    (hI : ∀ r, I r → I (step r)) :
    ∀ (w : List Bool) (r : Regs), I r →
      run (loop (reg c) body) (G (Function.update r c w)) =
        G (Function.update (step^[w.length] r) c []) := by
  intro w
  induction w with
  | nil => intro r _; rw [run_loop, G_reg, Function.update_self]; rfl
  | cons x w ih =>
    intro r hr
    rw [run_loop, G_reg, Function.update_self, List.length_cons, Function.iterate_succ_apply]
    have h1 : run body (tailAt (reg c) (G (Function.update r c (x :: w)))) =
        G (Function.update (step r) c w) := by
      rw [tailAt, G_reg, Function.update_self, update_G, Function.update_idem, List.tail_cons,
        hstep _ (hIc r w hr), hc]
    have h2 := ih (step r) (hI r hr)
    rw [run_loop, G_reg, Function.update_self] at h2
    rw [h1, h2, Function.iterate_succ_apply]

/-! ### Placed arithmetic -/

theorem run_powR (u : Fin 28 → Fin NT) (hu : Function.Injective u) {o b e m c : Fin NR}
    (h0 : u 0 = reg o) (h1 : u 1 = reg b) (h2 : u 2 = reg e) (h3 : u 3 = reg m) (h4 : u 4 = reg c)
    (hs : ∀ i : Fin 28, 5 ≤ i.val → NR ≤ (u i).val) (r : Regs)
    (hb : (r b).length = (r m).length) (hcl : (r c).length = (r m).length) (hm0 : r m ≠ [])
    (hbv : val (r b) < val (r m)) (hcv : val (r c) < val (r m))
    (hmv : 2 * val (r m) ≤ 2 ^ (r m).length) :
    run (map u powModP) (G r) = G (Function.update r o (powModW (r m) (r c) (r b) (r e))) := by
  rw [run_map_powModP hu (G r) (fun i hi => G_hi _ _ (hs i hi))
    (by rw [h1, h3, G_reg, G_reg]; exact hb) (by rw [h4, h3, G_reg, G_reg]; exact hcl)
    (by rw [h3, G_reg]; exact hm0) (by rw [h1, h3, G_reg, G_reg]; exact hbv)
    (by rw [h4, h3, G_reg, G_reg]; exact hcv) (by rw [h3, G_reg]; exact hmv)]
  rw [h0, h1, h2, h3, h4, G_reg, G_reg, G_reg, G_reg, update_G]

theorem run_mulR (u : Fin 20 → Fin NT) (hu : Function.Injective u) {o x y m : Fin NR}
    (h0 : u 0 = reg o) (h1 : u 1 = reg x) (h2 : u 2 = reg y) (h3 : u 3 = reg m)
    (hs : ∀ i : Fin 20, 4 ≤ i.val → NR ≤ (u i).val) (r : Regs)
    (hx : (r x).length = (r m).length) (hm0 : r m ≠ []) (hxv : val (r x) < val (r m))
    (hmv : 2 * val (r m) ≤ 2 ^ (r m).length) :
    run (map u mulModP) (G r) = G (Function.update r o (mulModW (r m) (r x) (r y))) := by
  rw [run_map_mulModP hu (G r) (fun i hi => G_hi _ _ (hs i hi))
    (by rw [h1, h3, G_reg, G_reg]; exact hx) (by rw [h3, G_reg]; exact hm0)
    (by rw [h1, h3, G_reg, G_reg]; exact hxv) (by rw [h3, G_reg]; exact hmv)]
  rw [h0, h1, h2, h3, G_reg, G_reg, G_reg, update_G]

theorem run_ltR (u : Fin 11 → Fin NT) (hu : Function.Injective u) {o x y : Fin NR}
    (h0 : u 0 = reg o) (h2 : u 2 = reg x) (h3 : u 3 = reg y)
    (hs : ∀ i : Fin 11, (i = 1 ∨ 4 ≤ i.val) → NR ≤ (u i).val) (r : Regs)
    (hl : (r x).length = (r y).length) (hx0 : r x ≠ []) :
    run (map u ltP) (G r) = G (Function.update r o [decide (val (r x) < val (r y))]) := by
  have hc : Clean11 (G r ∘ u) :=
    ⟨G_hi _ _ (hs 1 (Or.inl rfl)), fun i hi => G_hi _ _ (hs i (Or.inr hi))⟩
  rw [run_map_eq_update hu _ (G r) 0 _ (run_ltP _ hc (by simp [h2, h3, hl]) (by simp [h2, hx0]))]
  simp only [Function.comp_apply, h0, h2, h3, G_reg, update_G]

theorem run_subR (u : Fin 11 → Fin NT) (hu : Function.Injective u) {o x y : Fin NR}
    (h0 : u 0 = reg o) (h2 : u 2 = reg x) (h3 : u 3 = reg y)
    (hs : ∀ i : Fin 11, (i = 1 ∨ 4 ≤ i.val) → NR ≤ (u i).val) (r : Regs)
    (hl : (r x).length = (r y).length) :
    run (map u subP) (G r) = G (Function.update r o (subW (r x) (r y))) := by
  have hc : Clean11 (G r ∘ u) :=
    ⟨G_hi _ _ (hs 1 (Or.inl rfl)), fun i hi => G_hi _ _ (hs i (Or.inr hi))⟩
  rw [run_map_eq_update hu _ (G r) 0 _ (run_subP _ hc (by simp [h2, h3, hl]))]
  simp only [Function.comp_apply, h0, h2, h3, G_reg, update_G]

/-! ### The registers of the test -/

/-- The result `[decide (m prime)]`. -/
def rRES : Fin NR := 0
/-- `m`, in `W = ℓ + 2` bits. -/
def rM : Fin NR := 1
/-- `1`, in `W` bits. -/
def rONE : Fin NR := 2
/-- `2`, in `W` bits. -/
def rTWO : Fin NR := 3
/-- The constant `[true]`. -/
def rT1 : Fin NR := 4
/-- The constant `[false]`. -/
def rF1 : Fin NR := 5
/-- The hard-wired bases, `2ℓ` bits each, concatenated. -/
def rBAS : Fin NR := 6
/-- The counter of the bases (one bit per base). -/
def rKB : Fin NR := 7
/-- A template of `2ℓ` bits. -/
def rT2 : Fin NR := 8
/-- `m − 1`. -/
def rMM1 : Fin NR := 9
/-- `d` (the bits of `m − 1` above its `s` trailing zeros). -/
def rD : Fin NR := 10
/-- A word of length `s`. -/
def rS : Fin NR := 11
/-- A flag of the zero-dropping loop. -/
def rZ : Fin NR := 12
/-- A loop counter. -/
def rCNT : Fin NR := 13
/-- The counter of the extraction loop. -/
def rCNT2 : Fin NR := 14
/-- The current base, `2ℓ` bits. -/
def rA : Fin NR := 15
/-- The current base mod `m`. -/
def rAR : Fin NR := 16
/-- The running power `a^{2^i d} mod m`. -/
def rX : Fin NR := 17
/-- The liar flag. -/
def rL : Fin NR := 18
/-- An equality flag. -/
def rE : Fin NR := 19
/-- A popped bit. -/
def rFB : Fin NR := 20
/-- A comparison flag. -/
def rQ : Fin NR := 21
/-- A copy for the squaring. -/
def rY : Fin NR := 22
/-- The input `m` in `ℓ` bits. -/
def rIN : Fin NR := 23

/-! ### Placements -/

/-- The comparison `q := [x < y]`, scratch on tapes `24 … 31`. -/
def uLt (q x y : Fin NR) : Fin 11 → Fin NT := ![reg q, 24, reg x, reg y, 25, 26, 27, 28, 29, 30, 31]

theorem uLt_hi (q x y : Fin NR) : ∀ i : Fin 11, (i = 1 ∨ 4 ≤ i.val) → NR ≤ (uLt q x y i).val := by
  intro i hi
  fin_cases i <;> simp_all [uLt] <;> decide

/-- `MM1 := subW M ONE`. -/
def uSub : Fin 11 → Fin NT := ![reg rMM1, 24, reg rM, reg rONE, 25, 26, 27, 28, 29, 30, 31]

/-- `AR := (ONE · A) mod M` (the base reduced mod `m`). -/
def uRed : Fin 20 → Fin NT :=
  ![reg rAR, reg rONE, reg rA, reg rM, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

/-- `AR := (X · Y) mod M` (the squaring). -/
def uSq : Fin 20 → Fin NT :=
  ![reg rAR, reg rX, reg rY, reg rM, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

/-- `X := (ONE · AR^D) mod M`. -/
def uPow : Fin 28 → Fin NT :=
  ![reg rX, reg rAR, reg rD, reg rM, reg rONE, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36,
    37, 38, 39, 40, 41, 42, 43, 44, 45, 46]

theorem uSub_inj : Function.Injective uSub := by decide
theorem uRed_inj : Function.Injective uRed := by decide
theorem uSq_inj : Function.Injective uSq := by decide
theorem uPow_inj : Function.Injective uPow := by decide

theorem uSub_hi : ∀ i : Fin 11, (i = 1 ∨ 4 ≤ i.val) → NR ≤ (uSub i).val := by decide
theorem uRed_hi : ∀ i : Fin 20, 4 ≤ i.val → NR ≤ (uRed i).val := by decide
theorem uSq_hi : ∀ i : Fin 20, 4 ≤ i.val → NR ≤ (uSq i).val := by decide
theorem uPow_hi : ∀ i : Fin 28, 5 ≤ i.val → NR ≤ (uPow i).val := by decide

/-! ### Equality of two registers -/

/-- `e := [decide (val x = val y)]`, by two comparisons (flag `Q`). -/
def eqInto (e x y : Fin NR) : Prog NT :=
  map (uLt rQ x y) ltP ⨾ cp (reg e) (reg rT1) ⨾
    ifBit (reg rQ) (cp (reg e) (reg rF1)) (nop (reg e)) ⨾
    map (uLt rQ y x) ltP ⨾ ifBit (reg rQ) (cp (reg e) (reg rF1)) (nop (reg e)) ⨾ clr (reg rQ)

theorem run_eqInto (e x y : Fin NR) (h1 : Function.Injective (uLt rQ x y))
    (h2 : Function.Injective (uLt rQ y x)) (hex : e ≠ x) (hey : e ≠ y) (heQ : e ≠ rQ)
    (heT : e ≠ rT1) (heF : e ≠ rF1) (r : Regs) (hQ : r rQ = []) (hT : r rT1 = [true])
    (hF : r rF1 = [false]) (hl : (r x).length = (r y).length) (hx0 : r x ≠ []) :
    run (eqInto e x y) (G r) = G (Function.update r e [decide (val (r x) = val (r y))]) := by
  have hxQ : x ≠ rQ := fun h => by
    have := @h1 0 2 (by simp [uLt, h]); exact absurd this (by decide)
  have hyQ : y ≠ rQ := fun h => by
    have := @h1 0 3 (by simp [uLt, h]); exact absurd this (by decide)
  have hy0 : r y ≠ [] := fun h => hx0 (List.eq_nil_of_length_eq_zero (by rw [hl, h]; rfl))
  have hQT : rQ ≠ rT1 := by decide
  have hQF : rQ ≠ rF1 := by decide
  have hxe := hex.symm
  have hye := hey.symm
  have hQe := heQ.symm
  have hTe := heT.symm
  have hFe := heF.symm
  have hQx := hxQ.symm
  have hQy := hyQ.symm
  have hTQ := hQT.symm
  have hFQ := hQF.symm
  simp only [eqInto, run_seq]
  rw [run_ltR _ h1 rfl rfl rfl (uLt_hi _ _ _) r hl hx0, run_cpR, run_ifBitR]
  simp only [Function.update_self, Function.update_of_ne, ne_eq, hxe, hye, hQe, hTe, hFe, hQx, hQy,
    hTQ, hFQ, hex, hey, heQ, heT, heF, hxQ, hyQ, hQT, hQF, not_false_eq_true, hT, hd_cons]
  have hl' : (r y).length = (r x).length := hl.symm
  by_cases hxy : val (r x) < val (r y)
  · simp only [hxy, decide_true, if_true]
    rw [run_cpR]
    simp only [Function.update_self, Function.update_of_ne, ne_eq, hxe, hye, hQe, hTe, hFe, hQx,
      hQy, hTQ, hFQ, hex, hey, heQ, heT, heF, hxQ, hyQ, hQT, hQF, not_false_eq_true, hF]
    rw [run_ltR _ h2 rfl rfl rfl (uLt_hi _ _ _) _ (by
        simp only [Function.update_of_ne, ne_eq, hxe, hye, hxQ, hyQ, not_false_eq_true]; exact hl')
        (by simp only [Function.update_of_ne, ne_eq, hye, hyQ, not_false_eq_true]; exact hy0),
      run_ifBitR]
    simp only [Function.update_self, hd_cons]
    split_ifs
    · rw [run_cpR, run_clrR]; congr 1; funext j
      by_cases hj : j = rQ <;> by_cases hj' : j = e <;> simp_all [Function.update_apply, Nat.ne_of_lt hxy]
    · rw [run_nopR, run_clrR]; congr 1; funext j
      by_cases hj : j = rQ <;> by_cases hj' : j = e <;> simp_all [Function.update_apply, Nat.ne_of_lt hxy]
  · simp only [hxy, decide_false, Bool.false_eq_true, if_false]
    rw [run_nopR]
    rw [run_ltR _ h2 rfl rfl rfl (uLt_hi _ _ _) _ (by
        simp only [Function.update_of_ne, ne_eq, hxe, hye, hxQ, hyQ, not_false_eq_true]; exact hl')
        (by simp only [Function.update_of_ne, ne_eq, hye, hyQ, not_false_eq_true]; exact hy0),
      run_ifBitR]
    simp only [Function.update_self, hd_cons, Function.update_of_ne, ne_eq, hxe, hye, hxQ, hyQ,
      not_false_eq_true]
    by_cases hyx : val (r y) < val (r x)
    · simp only [hyx, decide_true, if_true]
      rw [run_cpR, run_clrR]; congr 1; funext j
      by_cases hj : j = rQ <;> by_cases hj' : j = e <;> simp_all [Function.update_apply, Nat.ne_of_gt hyx]
    · simp only [hyx, decide_false, Bool.false_eq_true, if_false]
      rw [run_nopR, run_clrR]; congr 1; funext j
      have heqv : val (r x) = val (r y) := by omega
      by_cases hj : j = rQ <;> by_cases hj' : j = e <;> simp_all [Function.update_apply]

/-! ### Words -/

theorem toBits_two_pow_mul : ∀ (s W d : ℕ), s ≤ W →
    toBits W (2 ^ s * d) = List.replicate s false ++ toBits (W - s) d
  | 0, W, d, _ => by simp
  | s + 1, 0, d, h => by omega
  | s + 1, W + 1, d, h => by
    have h2 : 2 ^ (s + 1) * d = 2 * (2 ^ s * d) := by ring
    rw [toBits, h2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
      toBits_two_pow_mul s W d (by omega)]
    simp [List.replicate_succ, Nat.mul_mod_right]

/-- The first `j` bits of `b`, padded with `false`. -/
def heads (j : ℕ) (b : List Bool) : List Bool := (List.range j).map fun i => hd (b.drop i)

theorem heads_succ (j : ℕ) (b : List Bool) : heads (j + 1) b = heads j b ++ [hd (b.drop j)] := by
  simp [heads, List.range_succ]

theorem length_heads (j : ℕ) (b : List Bool) : (heads j b).length = j := by simp [heads]

theorem heads_append : ∀ (w rest : List Bool), heads w.length (w ++ rest) = w
  | [], rest => rfl
  | x :: w, rest => by
    have := heads_append w rest
    simp only [heads, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.drop_zero, List.cons_append, hd_cons] at this ⊢
    congr 1

/-! ### The zero-dropping loop -/

/-- `if Z then nop else if D starts with 1 then Z := 1 else D := tail D`. -/
def dropBody : Prog NT :=
  ifBit (reg rZ) (nop (reg rZ)) (ifBit (reg rD) (cp (reg rZ) (reg rT1)) (prim (.tail (reg rD))))

def dropStep (r : Regs) : Regs :=
  if hd (r rZ) = true then r
  else if hd (r rD) = true then Function.update r rZ (r rT1) else Function.update r rD (r rD).tail

theorem run_dropBody (r : Regs) : run dropBody (G r) = G (dropStep r) := by
  simp only [dropBody, dropStep, run_ifBitR]
  split_ifs
  · exact run_nopR _ _
  · exact run_cpR _ _ _
  · exact run_tailR _ _

theorem dropStep_cnt (r : Regs) (w : List Bool) :
    dropStep (Function.update r rCNT w) = Function.update (dropStep r) rCNT w := by
  have h1 : rZ ≠ rCNT := by decide
  have h2 : rD ≠ rCNT := by decide
  have h3 : rT1 ≠ rCNT := by decide
  simp only [dropStep, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  split_ifs
  · rfl
  · exact Function.update_comm h1.symm _ _ _
  · exact Function.update_comm h2.symm _ _ _

theorem dropStep_zeros (t : List Bool) : ∀ (j : ℕ) (r : Regs), r rZ = [false] →
    r rD = List.replicate j false ++ t → dropStep^[j] r = Function.update r rD t
  | 0, r, _, hD => by
    simp only [List.replicate_zero, List.nil_append] at hD
    simp only [Function.iterate_zero, id]; rw [← hD, Function.update_eq_self]
  | j + 1, r, hZ, hD => by
    rw [Function.iterate_succ_apply]
    have hs : dropStep r = Function.update r rD (List.replicate j false ++ t) := by
      simp only [dropStep, hZ, hD, List.replicate_succ, List.cons_append, hd_cons]
      rfl
    rw [hs, dropStep_zeros t j _ (by rw [Function.update_of_ne (by decide)]; exact hZ)
      (Function.update_self _ _ _), Function.update_idem]

theorem dropStep_fix : ∀ (j : ℕ) (r : Regs), r rZ = [true] → dropStep^[j] r = r
  | 0, r, _ => rfl
  | j + 1, r, h => by
    rw [Function.iterate_succ_apply]
    have : dropStep r = r := by simp [dropStep, h]
    rw [this, dropStep_fix j r h]

/-- **The zero-dropping loop**: from `D = 0^s 1 t`, `Z = [false]`, any `n > s` rounds leave
`D = 1 t` and `Z = [true]`. -/
theorem dropStep_iter (r : Regs) (s n : ℕ) (t : List Bool) (hn : s < n) (hZ : r rZ = [false])
    (hT : r rT1 = [true]) (hD : r rD = List.replicate s false ++ true :: t) :
    dropStep^[n] r = Function.update (Function.update r rD (true :: t)) rZ [true] := by
  obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 + s := ⟨n - s - 1, by omega⟩
  rw [Function.iterate_add_apply, dropStep_zeros (true :: t) s r hZ hD, Function.iterate_succ_apply]
  have h1 : dropStep (Function.update r rD (true :: t)) =
      Function.update (Function.update r rD (true :: t)) rZ [true] := by
    have hZD : rZ ≠ rD := by decide
    have hTD : rT1 ≠ rD := by decide
    simp [dropStep, Function.update_of_ne hZD, Function.update_of_ne hTD, hZ, hT]
  rw [h1, dropStep_fix c _ (Function.update_self _ _ _)]

/-! ### The loop measuring `s` -/

def sStep (r : Regs) : Regs := Function.update r rS (r rS).tail

theorem sStep_cnt (r : Regs) (w : List Bool) :
    sStep (Function.update r rCNT w) = Function.update (sStep r) rCNT w := by
  have h1 : rS ≠ rCNT := by decide
  simp only [sStep, Function.update_of_ne h1]
  exact Function.update_comm h1.symm _ _ _

theorem sStep_iter : ∀ (j : ℕ) (r : Regs), sStep^[j] r = Function.update r rS ((r rS).drop j)
  | 0, r => by simp
  | j + 1, r => by
    rw [Function.iterate_succ_apply', sStep_iter j r, sStep]
    simp [List.tail_drop]

/-! ### The extraction loop -/

/-- Pop a bit of the bases and shift it into `A`. -/
def extBody : Prog NT := pp (reg rBAS) (reg rFB) ⨾ push (reg rA) (reg rFB) ⨾ clr (reg rFB)

def extStep (r : Regs) : Regs :=
  Function.update (Function.update r rBAS (r rBAS).tail) rA ((r rA ++ [hd (r rBAS)]).tail)

theorem hd_take_one (l : List Bool) : hd (l.take 1) = hd l := by cases l <;> rfl

theorem run_extBody (r : Regs) (hFB : r rFB = []) : run extBody (G r) = G (extStep r) := by
  simp only [extBody, run_seq, run_ppR, run_pushR, run_clrR]
  congr 1
  funext j
  have h1 : rFB ≠ rA := by decide
  have h2 : rFB ≠ rBAS := by decide
  have h3 : rA ≠ rBAS := by decide
  by_cases hj1 : j = rFB
  · subst hj1; simp [extStep, Function.update_apply, hFB, h1, h2]
  · by_cases hj2 : j = rA
    · subst hj2; simp [extStep, Function.update_apply, h1.symm, h3, hd_take_one]
    · simp [extStep, Function.update_apply, hj1, hj2]

theorem extStep_cnt (r : Regs) (w : List Bool) :
    extStep (Function.update r rCNT2 w) = Function.update (extStep r) rCNT2 w := by
  have h1 : rBAS ≠ rCNT2 := by decide
  have h2 : rA ≠ rCNT2 := by decide
  simp only [extStep, Function.update_of_ne h1, Function.update_of_ne h2]
  rw [Function.update_comm h1.symm, Function.update_comm h2.symm]

theorem extStep_iter (a b : List Bool) : ∀ (j : ℕ) (r : Regs), r rBAS = b → r rA = a →
    extStep^[j] r = Function.update (Function.update r rBAS (b.drop j)) rA
      ((a ++ heads j b).drop j)
  | 0, r, hb, ha => by
    simp only [Function.iterate_zero, id, List.drop_zero, heads, List.range_zero, List.map_nil,
      List.append_nil]
    rw [← hb, ← ha]; simp
  | j + 1, r, hb, ha => by
    rw [Function.iterate_succ_apply', extStep_iter a b j r hb ha, extStep]
    have hBA : rA ≠ rBAS := by decide
    have hl : j ≤ (a ++ heads j b).length := by simp [length_heads]
    have key : ((a ++ heads j b).drop j ++ [hd (b.drop j)]).tail =
        (a ++ heads (j + 1) b).drop (j + 1) := by
      rw [heads_succ, ← List.append_assoc, ← List.tail_drop, List.drop_append_of_le_length hl]
    simp only [Function.update_self, Function.update_of_ne hBA, Function.update_of_ne hBA.symm,
      List.tail_drop, key]
    funext t
    by_cases h1 : t = rA
    · subst h1; simp [Function.update_apply, hBA]
    · by_cases h2 : t = rBAS
      · subst h2; simp [Function.update_apply, hBA.symm]
      · simp [Function.update_apply, h1, h2]

/-! ### The squaring loop -/

/-- One round of the squaring loop: `L := L ∨ [X = m − 1]`, then `X := X² mod m`. -/
def sqBody : Prog NT :=
  eqInto rE rX rMM1 ⨾ ifBit (reg rE) (cp (reg rL) (reg rT1)) (nop (reg rL)) ⨾ clr (reg rE) ⨾
    cp (reg rY) (reg rX) ⨾ map uSq mulModP ⨾ cp (reg rX) (reg rAR) ⨾ clr (reg rAR) ⨾ clr (reg rY)

/-- The registers the arithmetic reads, with their invariants. -/
def ArInv (r : Regs) : Prop :=
  r rQ = [] ∧ r rE = [] ∧ r rY = [] ∧ r rAR = [] ∧ r rT1 = [true] ∧ r rF1 = [false] ∧
    (r rMM1).length = (r rM).length ∧ r rM ≠ [] ∧ 2 * val (r rM) ≤ 2 ^ (r rM).length

/-- The invariant of the squaring loop. -/
def SqInv (r : Regs) : Prop :=
  ArInv r ∧ (r rX).length = (r rM).length ∧ val (r rX) < val (r rM)

def sqStep (r : Regs) : Regs :=
  Function.update (Function.update r rL (if val (r rX) = val (r rMM1) then [true] else r rL)) rX
    (mulModW (r rM) (r rX) (r rX))

theorem uLt_QXM_inj : Function.Injective (uLt rQ rX rMM1) := by decide
theorem uLt_QMX_inj : Function.Injective (uLt rQ rMM1 rX) := by decide

theorem run_sqBody (r : Regs) (h : SqInv r) : run sqBody (G r) = G (sqStep r) := by
  obtain ⟨⟨hQ, hE, hY, hAR, hT, hF, hMM, hM0, hMv⟩, hX, hXv⟩ := h
  have hX0 : r rX ≠ [] := fun h0 => hM0 (List.eq_nil_of_length_eq_zero (by rw [← hX, h0]; rfl))
  simp only [sqBody, run_seq]
  rw [run_eqInto rE rX rMM1 uLt_QXM_inj uLt_QMX_inj (by decide) (by decide) (by decide)
    (by decide) (by decide) r hQ hT hF (by rw [hX, hMM]) hX0, run_ifBitR]
  simp only [Function.update_self, hd_cons, decide_eq_true_eq]
  have e1 : ∀ v, Function.update r rE v rT1 = [true] := fun v => by
    rw [Function.update_of_ne (by decide)]; exact hT
  split_ifs with hc
  · rw [run_cpR, e1, run_clrR, run_cpR, run_mulR uSq uSq_inj rfl rfl rfl rfl uSq_hi _
      (by simp (config := {decide := true}) [Function.update_apply, hX])
      (by simp (config := {decide := true}) [Function.update_apply, hM0])
      (by simp (config := {decide := true}) [Function.update_apply, hXv])
      (by simp (config := {decide := true}) [Function.update_apply, hMv]),
      run_cpR, run_clrR, run_clrR]
    congr 1
    funext j
    simp only [sqStep, Function.update_apply, if_pos hc]
    by_cases h1 : j = rE
    · subst h1; simp (config := {decide := true}) [hE]
    by_cases h2 : j = rY
    · subst h2; simp (config := {decide := true}) [hY]
    by_cases h3 : j = rAR
    · subst h3; simp (config := {decide := true}) [hAR]
    by_cases h4 : j = rX
    · subst h4; simp (config := {decide := true})
    by_cases h5 : j = rL
    · subst h5; simp (config := {decide := true})
    simp [h1, h2, h3, h4, h5]
  · rw [run_nopR, run_clrR, run_cpR, run_mulR uSq uSq_inj rfl rfl rfl rfl uSq_hi _
      (by simp (config := {decide := true}) [Function.update_apply, hX])
      (by simp (config := {decide := true}) [Function.update_apply, hM0])
      (by simp (config := {decide := true}) [Function.update_apply, hXv])
      (by simp (config := {decide := true}) [Function.update_apply, hMv]),
      run_cpR, run_clrR, run_clrR]
    congr 1
    funext j
    simp only [sqStep, Function.update_apply, if_neg hc]
    by_cases h1 : j = rE
    · subst h1; simp (config := {decide := true}) [hE]
    by_cases h2 : j = rY
    · subst h2; simp (config := {decide := true}) [hY]
    by_cases h3 : j = rAR
    · subst h3; simp (config := {decide := true}) [hAR]
    by_cases h4 : j = rX
    · subst h4; simp (config := {decide := true})
    by_cases h5 : j = rL
    · subst h5; simp (config := {decide := true})
    simp [h1, h2, h3, h4, h5]

theorem sqStep_cnt (r : Regs) (w : List Bool) :
    sqStep (Function.update r rCNT w) = Function.update (sqStep r) rCNT w := by
  have h1 : rL ≠ rCNT := by decide
  have h2 : rX ≠ rCNT := by decide
  have h3 : rM ≠ rCNT := by decide
  have h4 : rMM1 ≠ rCNT := by decide
  simp only [sqStep, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
    Function.update_of_ne h4]
  rw [Function.update_comm h1.symm, Function.update_comm h2.symm]

theorem arInv_update {r : Regs} (h : ArInv r) (j : Fin NR) (v : List Bool)
    (hj : j ∉ [rQ, rE, rY, rAR, rT1, rF1, rMM1, rM]) : ArInv (Function.update r j v) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hj
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  simp only [ArInv, Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
    Function.update_of_ne (Ne.symm h3), Function.update_of_ne (Ne.symm h4),
    Function.update_of_ne (Ne.symm h5), Function.update_of_ne (Ne.symm h6),
    Function.update_of_ne (Ne.symm h7), Function.update_of_ne (Ne.symm h8)]
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

theorem sqInv_step {r : Regs} (h : SqInv r) : SqInv (sqStep r) := by
  obtain ⟨hA, hX, hXv⟩ := h
  have hM : (0 : ℕ) < val (r rM) := by omega
  refine ⟨arInv_update (arInv_update hA _ _ (by decide)) _ _ (by decide), ?_, ?_⟩
  · simp only [sqStep, Function.update_self, Function.update_of_ne (show rM ≠ rX by decide),
      Function.update_of_ne (show rM ≠ rL by decide), length_mulModW]
  · simp only [sqStep, Function.update_self, Function.update_of_ne (show rM ≠ rX by decide),
      Function.update_of_ne (show rM ≠ rL by decide)]
    rw [val_mulModW _ _ hM.ne']
    exact Nat.mod_lt _ hM

theorem sqInv_cnt {r : Regs} (h : SqInv r) (w : List Bool) : SqInv (Function.update r rCNT w) := by
  obtain ⟨hA, hX, hXv⟩ := h
  refine ⟨arInv_update hA _ _ (by decide), ?_, ?_⟩ <;>
    simpa [Function.update_of_ne (show rM ≠ rCNT by decide),
      Function.update_of_ne (show rX ≠ rCNT by decide)]

theorem exists_succ_iff (P : ℕ → Prop) (j : ℕ) :
    (∃ i, i < j + 1 ∧ P i) ↔ P 0 ∨ ∃ i, i < j ∧ P (i + 1) := by
  constructor
  · rintro ⟨i, hi, hp⟩
    rcases i with _ | i
    · exact Or.inl hp
    · exact Or.inr ⟨i, by omega, hp⟩
  · rintro (h | ⟨i, hi, hp⟩)
    · exact ⟨0, by omega, h⟩
    · exact ⟨i + 1, by omega, hp⟩

/-- **The squaring loop**: `j` rounds from `X = x`, `L = [b]` give
`L = [b ∨ ∃ i < j, x^{2^i} mod m = m − 1]` and `X = x^{2^j} mod m`. -/
theorem sqStep_iter (m mm1 : ℕ) : ∀ (j : ℕ) (r : Regs) (x : ℕ) (b : Bool), SqInv r →
    val (r rM) = m → val (r rMM1) = mm1 → r rX = toBits (r rM).length x → x < m → r rL = [b] →
    sqStep^[j] r = Function.update (Function.update r rL
      [b || decide (∃ i, i < j ∧ x ^ 2 ^ i % m = mm1)]) rX (toBits (r rM).length (x ^ 2 ^ j % m))
  | 0, r, x, b, _, _, _, hX, hx, hL => by
    have hb : (b || decide (∃ i, i < 0 ∧ x ^ 2 ^ i % m = mm1)) = b := by simp
    rw [hb, pow_zero, pow_one, Nat.mod_eq_of_lt hx, ← hX, ← hL]
    simp
  | j + 1, r, x, b, hI, hm, hmm, hX, hx, hL => by
    have hM : 0 < m := by omega
    have hxv : val (r rX) = x := by
      rw [hX, val_toBits, Nat.mod_eq_of_lt (lt_of_lt_of_le hx (hm ▸ (val_lt _).le))]
    have hLX : rL ≠ rX := by decide
    have hMX : rM ≠ rX := by decide
    have hML : rM ≠ rL := by decide
    have hMMX : rMM1 ≠ rX := by decide
    have hMML : rMM1 ≠ rL := by decide
    rw [Function.iterate_succ_apply]
    set r' := sqStep r with hr'
    have h1 : val (r' rM) = m := by
      simp only [hr', sqStep, Function.update_of_ne hMX, Function.update_of_ne hML, hm]
    have h2 : val (r' rMM1) = mm1 := by
      simp only [hr', sqStep, Function.update_of_ne hMMX, Function.update_of_ne hMML, hmm]
    have hlen : (r' rM).length = (r rM).length := by
      simp only [hr', sqStep, Function.update_of_ne hMX, Function.update_of_ne hML]
    have h3 : r' rX = toBits (r' rM).length (x * x % m) := by
      simp only [hr', sqStep, Function.update_self, Function.update_of_ne hMX,
        Function.update_of_ne hML, mulModW, hxv, hm]
    have h4 : r' rL = [b || decide (x = mm1)] := by
      simp only [hr', sqStep, Function.update_of_ne hLX, Function.update_self, hxv, hmm, hL]
      by_cases hc : x = mm1 <;> simp [hc]
    rw [sqStep_iter m mm1 j r' (x * x % m) _ (sqInv_step hI) h1 h2 h3 (Nat.mod_lt _ hM) h4, hlen]
    have e1 : (x * x % m) ^ 2 ^ j % m = x ^ 2 ^ (j + 1) % m := by
      rw [← Nat.pow_mod, ← pow_two, ← pow_mul, ← pow_succ']
    have e2 : ((b || decide (x = mm1)) || decide (∃ i, i < j ∧ (x * x % m) ^ 2 ^ i % m = mm1)) =
        (b || decide (∃ i, i < j + 1 ∧ x ^ 2 ^ i % m = mm1)) := by
      have : (∃ i, i < j + 1 ∧ x ^ 2 ^ i % m = mm1) ↔
          (x = mm1 ∨ ∃ i, i < j ∧ (x * x % m) ^ 2 ^ i % m = mm1) := by
        rw [exists_succ_iff]
        apply or_congr
        · rw [pow_zero, pow_one, Nat.mod_eq_of_lt hx]
        · apply exists_congr; intro i; apply and_congr_right; intro _
          rw [← Nat.pow_mod, ← pow_two, ← pow_mul, ← pow_succ']
      rw [Bool.or_assoc, decide_eq_decide.mpr this, Bool.decide_or]
    rw [e1, e2]
    simp only [hr', sqStep]
    rw [Function.update_comm hLX.symm, Function.update_idem, Function.update_idem]

/-! ### The strong-liar check of one reduced base -/

/-- With the base mod `m` in `AR` (nonzero): `X := AR^D mod m`, `L := [X = 1]`, `|S|` rounds of the
squaring loop, and `RES := [false]` unless `L`. -/
def wit : Prog NT :=
  map uPow powModP ⨾ clr (reg rAR) ⨾ eqInto rL rX rONE ⨾ cp (reg rCNT) (reg rS) ⨾
    loop (reg rCNT) sqBody ⨾ ifBit (reg rL) (nop (reg rRES)) (cp (reg rRES) (reg rF1)) ⨾
    clr (reg rX) ⨾ clr (reg rL)

/-- The liar test computed by `wit`, for `x₀ = a^d mod m`. -/
def liarB (m x0 s : ℕ) : Bool :=
  decide (x0 = 1) || decide (∃ i, i < s ∧ x0 ^ 2 ^ i % m = m - 1)

theorem uLt_QXO_inj : Function.Injective (uLt rQ rX rONE) := by decide
theorem uLt_QOX_inj : Function.Injective (uLt rQ rONE rX) := by decide

theorem run_wit (r : Regs) (hA : ArInv (Function.update r rAR [])) (hX : r rX = [])
    (hL : r rL = []) (hC : r rCNT = []) (hO : (r rONE).length = (r rM).length)
    (hOv : val (r rONE) = 1) (hM1 : 1 < val (r rM)) (hMM : val (r rMM1) = val (r rM) - 1)
    (hAR : (r rAR).length = (r rM).length) (hARv : val (r rAR) < val (r rM)) :
    run wit (G r) = G (Function.update (Function.update r rAR []) rRES
      (if liarB (val (r rM)) (val (r rAR) ^ val (r rD) % val (r rM)) (r rS).length
        then r rRES else r rF1)) := by
  have hA' := hA
  obtain ⟨hQ, hE, hY, -, hT, hF, hMMl, hM0, hMv⟩ := hA'
  simp only [Function.update_of_ne (show rQ ≠ rAR by decide),
    Function.update_of_ne (show rE ≠ rAR by decide), Function.update_of_ne (show rY ≠ rAR by decide),
    Function.update_of_ne (show rT1 ≠ rAR by decide), Function.update_of_ne (show rF1 ≠ rAR by decide),
    Function.update_of_ne (show rMM1 ≠ rAR by decide),
    Function.update_of_ne (show rM ≠ rAR by decide)] at hQ hE hY hT hF hMMl hM0 hMv
  set m := val (r rM) with hm
  set W := (r rM).length with hW
  set x0 := val (r rAR) ^ val (r rD) % m with hx0
  have hm0 : 0 < m := by omega
  have hmW : m < 2 ^ W := val_lt _
  have hx0m : x0 < m := Nat.mod_lt _ hm0
  simp only [wit, run_seq]
  rw [run_powR uPow uPow_inj rfl rfl rfl rfl rfl uPow_hi r hAR hO hM0 hARv (by omega) hMv, run_clrR]
  have ePow : powModW (r rM) (r rONE) (r rAR) (r rD) = toBits W x0 := by
    simp only [powModW, hOv, one_mul]; rfl
  rw [ePow]
  set r1 := Function.update (Function.update r rX (toBits W x0)) rAR [] with hr1
  have hvx : val (toBits W x0) = x0 := by rw [val_toBits, Nat.mod_eq_of_lt (by omega)]
  rw [run_eqInto rL rX rONE uLt_QXO_inj uLt_QOX_inj (by decide) (by decide) (by decide) (by decide)
    (by decide) r1 (by simp (config := {decide := true}) [hr1, hQ])
    (by simp (config := {decide := true}) [hr1, hT]) (by simp (config := {decide := true}) [hr1, hF])
    (by simp (config := {decide := true}) [hr1, hO]) (by
      simp (config := {decide := true}) only [hr1, Function.update_of_ne, Function.update_self,
        ne_eq, not_false_eq_true]
      intro h
      have := congrArg List.length h
      rw [length_toBits, List.length_nil] at this
      exact hM0 (List.eq_nil_of_length_eq_zero this)), run_cpR]
  simp (config := {decide := true}) only [hr1, Function.update_self, Function.update_of_ne, ne_eq,
    not_false_eq_true, hvx, hOv]
  set r2 := Function.update (Function.update (Function.update r rX (toBits W x0)) rAR []) rL
    [decide (x0 = 1)] with hr2
  have hI2 : SqInv r2 := by
    refine ⟨?_, ?_, ?_⟩
    · simp (config := {decide := true}) [ArInv, hr2, hQ, hE, hY, hT, hF, hMMl, hM0, hW]; exact hMv
    · simp (config := {decide := true}) [hr2, hW]
    · simp (config := {decide := true}) [hr2, hvx]; exact hx0m
  have hloop := run_loopR rCNT sqBody sqStep SqInv run_sqBody sqStep_cnt (fun r w h => sqInv_cnt h w)
    (fun r h => sqInv_step h) (r rS) r2 hI2
  rw [hloop]
  rw [sqStep_iter m (m - 1) (r rS).length r2 x0 (decide (x0 = 1)) hI2
    (by simp (config := {decide := true}) [hr2, hm]) (by simp (config := {decide := true}) [hr2, hMM])
    (by simp (config := {decide := true}) [hr2, hW]) hx0m (by simp (config := {decide := true}) [hr2]),
    run_ifBitR]
  simp only [Function.update_of_ne (show rL ≠ rCNT by decide), Function.update_of_ne
    (show rL ≠ rX by decide), Function.update_self, hd_cons]
  have hlb : (decide (x0 = 1) || decide (∃ i, i < (r rS).length ∧ x0 ^ 2 ^ i % m = m - 1)) =
      liarB m x0 (r rS).length := rfl
  rw [hlb]
  split_ifs with hc
  · rw [run_nopR, run_clrR, run_clrR]
    congr 1; funext j
    by_cases h1 : j = rX
    · subst h1; simp (config := {decide := true}) [hX]
    by_cases h2 : j = rL
    · subst h2; simp (config := {decide := true}) [hL]
    by_cases h3 : j = rCNT
    · subst h3; simp (config := {decide := true}) [hC]
    by_cases h4 : j = rAR
    · subst h4; simp (config := {decide := true}) [hr2]
    by_cases h5 : j = rRES
    · subst h5; simp (config := {decide := true}) [hr2]
    simp [hr2, h1, h2, h3, h4, h5]
  · rw [run_cpR, run_clrR, run_clrR]
    congr 1; funext j
    by_cases h1 : j = rX
    · subst h1; simp (config := {decide := true}) [hX]
    by_cases h2 : j = rL
    · subst h2; simp (config := {decide := true}) [hL]
    by_cases h3 : j = rCNT
    · subst h3; simp (config := {decide := true}) [hC]
    by_cases h4 : j = rAR
    · subst h4; simp (config := {decide := true}) [hr2]
    by_cases h5 : j = rRES
    · subst h5; simp (config := {decide := true}) [hr2]
    simp [hr2, h1, h2, h3, h4, h5]

/-! ### One base -/

/-- Process the next base: extract its `2ℓ` bits into `A`, reduce it mod `m` into `AR`, and run
the liar check unless `AR = 0`. -/
def baseBody : Prog NT :=
  cp (reg rCNT2) (reg rT2) ⨾ cp (reg rA) (reg rT2) ⨾ loop (reg rCNT2) extBody ⨾ map uRed mulModP ⨾
    map (uLt rFB rAR rONE) ltP ⨾ ifBit (reg rFB) (nop (reg rRES)) wit ⨾ clr (reg rFB) ⨾
    clr (reg rAR) ⨾ clr (reg rA)

/-- The base `a` passes for `m` (with `d`, `s`): a multiple of `m`, or a strong liar. -/
def okB (m a d s : ℕ) : Bool := decide (a % m = 0) || liarB m ((a % m) ^ d % m) s

/-- The invariant of the base loop. -/
def BaseInv (r : Regs) : Prop :=
  ArInv r ∧ r rX = [] ∧ r rL = [] ∧ r rCNT = [] ∧ r rCNT2 = [] ∧ r rA = [] ∧ r rFB = [] ∧
    (r rONE).length = (r rM).length ∧ val (r rONE) = 1 ∧ 1 < val (r rM) ∧
    val (r rMM1) = val (r rM) - 1

def baseStep (r : Regs) : Regs :=
  Function.update (Function.update r rBAS ((r rBAS).drop (r rT2).length)) rRES
    (if okB (val (r rM)) (val (heads (r rT2).length (r rBAS))) (val (r rD)) (r rS).length
      then r rRES else r rF1)

theorem uLt_FAO_inj : Function.Injective (uLt rFB rAR rONE) := by decide

theorem run_baseBody (r : Regs) (h : BaseInv r) : run baseBody (G r) = G (baseStep r) := by
  obtain ⟨hA, hX, hL, hC, hC2, hAa, hFB, hO, hOv, hM1, hMM⟩ := h
  have hA' := hA
  obtain ⟨hQ, hE, hY, hAR, hT, hF, hMMl, hM0, hMv⟩ := hA'
  have hm0 : 0 < val (r rM) := by omega
  have hmW : val (r rM) < 2 ^ (r rM).length := val_lt _
  simp only [baseBody, run_seq]
  rw [run_cpR, run_cpR, Function.update_of_ne (show rT2 ≠ rCNT2 by decide),
    Function.update_comm (show rCNT2 ≠ rA by decide)]
  have hloop := run_loopR rCNT2 extBody extStep (fun r => r rFB = []) (fun r h => run_extBody r h)
    extStep_cnt (fun r w h => by rw [Function.update_of_ne (by decide)]; exact h)
    (fun r h => by
      simp only [extStep]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h)
    (r rT2) (Function.update r rA (r rT2))
    (by rw [Function.update_of_ne (by decide)]; exact hFB)
  rw [hloop, extStep_iter (r rT2) (r rBAS) (r rT2).length _ (by rw [Function.update_of_ne (by decide)])
    (Function.update_self _ _ _), List.drop_left' rfl]
  set a := val (heads (r rT2).length (r rBAS)) with ha
  set r1 := Function.update (Function.update (Function.update (Function.update r rA (r rT2)) rBAS
    ((r rBAS).drop (r rT2).length)) rA (heads (r rT2).length (r rBAS))) rCNT2 [] with hr1
  rw [run_mulR uRed uRed_inj rfl rfl rfl rfl uRed_hi r1
    (by simp (config := {decide := true}) [hr1, hO])
    (by simp (config := {decide := true}) [hr1, hM0])
    (by simp (config := {decide := true}) [hr1, hOv]; omega)
    (by simp (config := {decide := true}) [hr1]; exact hMv)]
  have eRed : mulModW (r1 rM) (r1 rONE) (r1 rA) = toBits (r rM).length (a % val (r rM)) := by
    simp (config := {decide := true}) [hr1, mulModW, hOv, ha]
  rw [eRed]
  have hvAR : val (toBits (r rM).length (a % val (r rM))) = a % val (r rM) := by
    rw [val_toBits, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ hm0) hmW)]
  have hlAR : toBits (r rM).length (a % val (r rM)) ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [length_toBits, List.length_nil] at this
    exact hM0 (List.eq_nil_of_length_eq_zero this)
  set r2 := Function.update r1 rAR (toBits (r rM).length (a % val (r rM))) with hr2
  rw [run_ltR (uLt rFB rAR rONE) uLt_FAO_inj rfl rfl rfl (uLt_hi _ _ _) r2
    (by simp (config := {decide := true}) [hr2, hr1, hO])
    (by simp (config := {decide := true}) only [hr2, Function.update_self]; exact hlAR),
    run_ifBitR]
  have eQ : (Function.update r2 rFB [decide (val (r2 rAR) < val (r2 rONE))]) rFB =
      [decide (a % val (r rM) < 1)] := by
    simp (config := {decide := true}) [hr2, hr1, hvAR, hOv]
  rw [eQ, hd_cons]
  simp only [decide_eq_true_eq]
  by_cases hz : a % val (r rM) < 1
  · rw [if_pos hz, run_nopR, run_clrR, run_clrR, run_clrR]
    have hz' : a % val (r rM) = 0 := by omega
    have hok : okB (val (r rM)) a (val (r rD)) (r rS).length = true := by simp [okB, hz']
    congr 1; funext j
    simp only [baseStep, ← ha, hok, if_true]
    by_cases h1 : j = rA
    · subst h1; simp (config := {decide := true}) [hr2, hr1, hAa]
    by_cases h2 : j = rAR
    · subst h2; simp (config := {decide := true}) [hr2, hr1, hAR]
    by_cases h3 : j = rFB
    · subst h3; simp (config := {decide := true}) [hr2, hr1, hFB]
    by_cases h4 : j = rCNT2
    · subst h4; simp (config := {decide := true}) [hr2, hr1, hC2]
    by_cases h5 : j = rBAS
    · subst h5; simp (config := {decide := true}) [hr2, hr1]
    by_cases h6 : j = rRES
    · subst h6; simp (config := {decide := true}) [hr2, hr1]
    simp [hr2, hr1, h1, h2, h3, h4, h5, h6]
  · rw [if_neg hz]
    set r3 := Function.update r2 rFB [decide (val (r2 rAR) < val (r2 rONE))] with hr3
    have hw := run_wit r3
      (by
        simp (config := {decide := true}) [ArInv, hr3, hr2, hr1, hQ, hE, hY, hT, hF, hMMl, hM0]
        exact hMv)
      (by simp (config := {decide := true}) [hr3, hr2, hr1, hX])
      (by simp (config := {decide := true}) [hr3, hr2, hr1, hL])
      (by simp (config := {decide := true}) [hr3, hr2, hr1, hC])
      (by simp (config := {decide := true}) [hr3, hr2, hr1, hO])
      (by simp (config := {decide := true}) [hr3, hr2, hr1, hOv])
      (by simp (config := {decide := true}) [hr3, hr2, hr1]; exact hM1)
      (by simp (config := {decide := true}) [hr3, hr2, hr1, hMM])
      (by simp (config := {decide := true}) [hr3, hr2, hr1])
      (by simp (config := {decide := true}) [hr3, hr2, hr1, hvAR]; exact Nat.mod_lt _ hm0)
    rw [hw, run_clrR, run_clrR, run_clrR]
    have hok : okB (val (r rM)) a (val (r rD)) (r rS).length =
        liarB (val (r rM)) ((a % val (r rM)) ^ val (r rD) % val (r rM)) (r rS).length := by
      simp [okB, show a % val (r rM) ≠ 0 by omega]
    congr 1; funext j
    simp only [baseStep, ← ha, hok]
    by_cases h1 : j = rA
    · subst h1; simp (config := {decide := true}) [hr3, hr2, hr1, hAa]
    by_cases h2 : j = rAR
    · subst h2; simp (config := {decide := true}) [hr3, hr2, hr1, hAR]
    by_cases h3 : j = rFB
    · subst h3; simp (config := {decide := true}) [hr3, hr2, hr1, hFB]
    by_cases h4 : j = rCNT2
    · subst h4; simp (config := {decide := true}) [hr3, hr2, hr1, hC2]
    by_cases h5 : j = rBAS
    · subst h5; simp (config := {decide := true}) [hr3, hr2, hr1]
    by_cases h6 : j = rRES
    · subst h6; simp (config := {decide := true}) [hr3, hr2, hr1, hvAR]
    simp [hr3, hr2, hr1, h1, h2, h3, h4, h5, h6]

theorem baseStep_kb (r : Regs) (w : List Bool) :
    baseStep (Function.update r rKB w) = Function.update (baseStep r) rKB w := by
  simp (config := {decide := true}) only [baseStep, Function.update_of_ne, ne_eq,
    not_false_eq_true]
  rw [Function.update_comm (show rKB ≠ rBAS by decide), Function.update_comm
    (show rKB ≠ rRES by decide)]

theorem baseInv_kb {r : Regs} (h : BaseInv r) (w : List Bool) : BaseInv (Function.update r rKB w) := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) only [Function.update_of_ne, ne_eq, not_false_eq_true] <;>
    assumption

theorem baseInv_step {r : Regs} (h : BaseInv r) : BaseInv (baseStep r) := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) only [baseStep, Function.update_of_ne, ne_eq,
      not_false_eq_true] <;>
    assumption

/-- The word of the bases, `n` bits each. -/
def basesWord (n : ℕ) (bl : List ℕ) : List Bool := (bl.map (toBits n)).flatten

/-- **The base loop**: over the word of the bases `bl`, `RES = [c]` becomes
`[c ∧ every base of bl passes]`. -/
theorem baseStep_list (n : ℕ) : ∀ (bl : List ℕ) (r : Regs) (rest : List Bool) (c : Bool),
    BaseInv r → (r rT2).length = n → (∀ a ∈ bl, a < 2 ^ n) →
    r rBAS = basesWord n bl ++ rest → r rRES = [c] →
    baseStep^[bl.length] r = Function.update (Function.update r rBAS rest) rRES
      [c && bl.all fun a => okB (val (r rM)) a (val (r rD)) (r rS).length]
  | [], r, rest, c, _, _, _, hB, hR => by
    simp only [basesWord, List.map_nil, List.flatten_nil, List.nil_append] at hB
    simp only [List.length_nil, Function.iterate_zero, id, List.all_nil, Bool.and_true]
    rw [← hB, ← hR, Function.update_eq_self, Function.update_eq_self]
  | a :: bl, r, rest, c, hI, hn, ha, hB, hR => by
    rw [List.length_cons, Function.iterate_succ_apply]
    have hF := hI.1.2.2.2.2.2.1
    have hBa : r rBAS = toBits n a ++ (basesWord n bl ++ rest) := by
      rw [hB]; simp [basesWord]
    have hh : heads (r rT2).length (r rBAS) = toBits n a := by
      rw [hBa, hn]
      have := heads_append (toBits n a) (basesWord n bl ++ rest)
      rwa [length_toBits] at this
    have hva : val (toBits n a) = a := by
      rw [val_toBits, Nat.mod_eq_of_lt (ha a List.mem_cons_self)]
    have hd' : (r rBAS).drop (r rT2).length = basesWord n bl ++ rest := by
      rw [hBa, hn, List.drop_left' (length_toBits n a)]
    set c' := c && okB (val (r rM)) a (val (r rD)) (r rS).length with hc'
    have hs : baseStep r = Function.update (Function.update r rBAS (basesWord n bl ++ rest)) rRES
        [c'] := by
      simp only [baseStep, hh, hva, hd', hc', hR]
      by_cases hok : okB (val (r rM)) a (val (r rD)) (r rS).length = true
      · simp [hok]
      · simp [hok, hF]
    have e1 : ∀ j, j ≠ rBAS → j ≠ rRES → baseStep r j = r j := fun j h1 h2 => by
      rw [hs, Function.update_of_ne h2, Function.update_of_ne h1]
    rw [baseStep_list n bl (baseStep r) rest c' (baseInv_step hI)
      (by rw [e1 _ (by decide) (by decide), hn]) (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (by rw [hs, Function.update_of_ne (by decide), Function.update_self])
      (by rw [hs, Function.update_self]),
      e1 _ (by decide) (by decide), e1 _ (by decide) (by decide), e1 _ (by decide) (by decide), hs]
    simp only [List.all_cons, hc', Bool.and_assoc]
    rw [Function.update_comm (show rBAS ≠ rRES by decide), Function.update_idem,
      Function.update_comm (show rRES ≠ rBAS by decide), Function.update_idem]

/-! ### The split `m − 1 = 2^s d` -/

theorem mrD_odd {m : ℕ} (hm : 2 ≤ m) : mrD m % 2 = 1 := by
  have h := Nat.coprime_ordCompl Nat.prime_two (show m - 1 ≠ 0 by omega)
  have : Odd (mrD m) := Nat.coprime_two_left.mp h
  exact Nat.odd_iff.mp this

/-- **The bits of `m − 1`**: `s` zeros, then the bits of `d` (which start with a one). -/
theorem toBits_mm1 {m W : ℕ} (hm : 2 ≤ m) (hW : m < 2 ^ W) :
    mrS m < W ∧ toBits W (m - 1) = List.replicate (mrS m) false ++ toBits (W - mrS m) (mrD m) ∧
      hd (toBits (W - mrS m) (mrD m)) = true ∧ val (toBits (W - mrS m) (mrD m)) = mrD m := by
  have hsd := two_pow_mrS_mul_mrD m
  have hodd := mrD_odd hm
  have hd1 : 1 ≤ mrD m := by omega
  have hsW : mrS m < W := by
    have : 2 ^ mrS m < 2 ^ W := by
      calc 2 ^ mrS m ≤ 2 ^ mrS m * mrD m := Nat.le_mul_of_pos_right _ hd1
        _ < 2 ^ W := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  have hdlt : mrD m < 2 ^ (W - mrS m) := by
    by_contra hc
    push_neg at hc
    have : 2 ^ W ≤ 2 ^ mrS m * mrD m := by
      calc 2 ^ W = 2 ^ mrS m * 2 ^ (W - mrS m) := by rw [← pow_add, Nat.add_sub_cancel' hsW.le]
        _ ≤ 2 ^ mrS m * mrD m := Nat.mul_le_mul_left _ hc
    omega
  refine ⟨hsW, ?_, ?_, ?_⟩
  · rw [← hsd, toBits_two_pow_mul _ _ _ hsW.le]
  · obtain ⟨K, hK⟩ : ∃ K, W - mrS m = K + 1 := ⟨W - mrS m - 1, by omega⟩
    rw [hK, toBits]; simp [hodd]
  · rw [val_toBits, Nat.mod_eq_of_lt hdlt]

/-! ### The Miller–Rabin block (odd `m ≥ 3`) -/

/-- `MM1 := m − 1`, `D := d`, `S := 0^s`, then the base loop. -/
def mr : Prog NT :=
  clr (reg rE) ⨾ map uSub subP ⨾ cp (reg rD) (reg rMM1) ⨾ cp (reg rZ) (reg rF1) ⨾
    cp (reg rCNT) (reg rMM1) ⨾ loop (reg rCNT) dropBody ⨾ cp (reg rS) (reg rMM1) ⨾
    cp (reg rCNT) (reg rD) ⨾ loop (reg rCNT) (prim (.tail (reg rS))) ⨾ loop (reg rKB) baseBody

/-- The scratch registers of the test (blank at the start). -/
def scratchRegs : List (Fin NR) :=
  [rMM1, rD, rS, rZ, rCNT, rCNT2, rA, rAR, rX, rL, rFB, rQ, rY]

/-- The registers at the start of the test. -/
structure Pre (n : ℕ) (bl : List ℕ) (r : Regs) : Prop where
  res : r rRES = [true]
  oneL : (r rONE).length = (r rM).length
  oneV : val (r rONE) = 1
  twoL : (r rTWO).length = (r rM).length
  twoV : val (r rTWO) = 2
  t1 : r rT1 = [true]
  f1 : r rF1 = [false]
  mV : 2 * val (r rM) ≤ 2 ^ (r rM).length
  bas : r rBAS = basesWord n bl
  kb : (r rKB).length = bl.length
  t2 : (r rT2).length = n
  lt : ∀ a ∈ bl, a < 2 ^ n
  blank : ∀ j ∈ scratchRegs, r j = []

theorem run_sStep (r : Regs) : run (prim (.tail (reg rS))) (G r) = G (sStep r) := run_tailR _ _

theorem run_mr (n : ℕ) (bl : List ℕ) (r : Regs) (h : Pre n bl r) (hodd : val (r rM) % 2 = 1)
    (h3 : 3 ≤ val (r rM)) :
    ∃ r', run mr (G r) = G r' ∧
      r' rRES = [bl.all fun a => okB (val (r rM)) a (mrD (val (r rM))) (mrS (val (r rM)))] := by
  have hb := h.blank
  simp only [scratchRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hb
  obtain ⟨bMM1, bD, bS, bZ, bCNT, bCNT2, bA, bAR, bX, bL, bFB, bQ, bY⟩ := hb
  set m := val (r rM) with hm
  set W := (r rM).length with hW
  have hM0 : r rM ≠ [] := fun h0 => by rw [hm, h0] at h3; simp at h3
  have hmW : m < 2 ^ W := val_lt _
  obtain ⟨hsW, hbits, hhd, hvd⟩ := toBits_mm1 (show 2 ≤ m by omega) hmW
  simp only [mr, run_seq]
  rw [run_clrR, run_subR uSub uSub_inj rfl rfl rfl uSub_hi _
    (by simp (config := {decide := true}) [h.oneL])]
  have eMM : subW ((Function.update r rE []) rM) ((Function.update r rE []) rONE) =
      toBits W (m - 1) := by
    simp (config := {decide := true}) only [Function.update_of_ne, ne_eq, not_false_eq_true]
    have hl : (subW (r rM) (r rONE)).length = W := by simp [hW]
    have hv : val (subW (r rM) (r rONE)) = m - 1 := by
      rw [val_subW_of_le h.oneL.symm (by rw [h.oneV]; omega), h.oneV]
    rw [← hl, ← hv, toBits_val]
  rw [eMM, run_cpR, run_cpR, run_cpR]
  simp (config := {decide := true}) only [Function.update_self, Function.update_of_ne, ne_eq,
    not_false_eq_true, h.f1]
  set R1 := Function.update (Function.update (Function.update (Function.update r rE [])
    rMM1 (toBits W (m - 1))) rD (toBits W (m - 1))) rZ [false] with hR1
  have hloop1 := run_loopR rCNT dropBody dropStep (fun _ => True) (fun r _ => run_dropBody r)
    dropStep_cnt (fun _ _ _ => trivial) (fun _ _ => trivial) (toBits W (m - 1)) R1 trivial
  rw [hloop1, length_toBits]
  rw [dropStep_iter R1 (mrS m) W (toBits (W - mrS m - 1) (mrD m / 2)) hsW
    (by simp (config := {decide := true}) [hR1])
    (by simp (config := {decide := true}) [hR1, h.t1])
    (by
      simp (config := {decide := true}) only [hR1, Function.update_of_ne, Function.update_self,
        ne_eq, not_false_eq_true]
      rw [hbits]
      congr 1
      obtain ⟨K, hK⟩ : ∃ K, W - mrS m = K + 1 := ⟨W - mrS m - 1, by omega⟩
      rw [hK, toBits]
      simp only [hK, Nat.add_sub_cancel, List.cons.injEq, and_true]
      simpa [toBits, hK] using hhd)]
  have hDw : true :: toBits (W - mrS m - 1) (mrD m / 2) = toBits (W - mrS m) (mrD m) := by
    obtain ⟨K, hK⟩ : ∃ K, W - mrS m = K + 1 := ⟨W - mrS m - 1, by omega⟩
    have hodd' := mrD_odd (show 2 ≤ m by omega)
    rw [hK, toBits]; simp [hodd', hK]
  rw [hDw, run_cpR, run_cpR]
  simp (config := {decide := true}) only [Function.update_self, Function.update_of_ne, ne_eq,
    not_false_eq_true]
  have hR1M : R1 rMM1 = toBits W (m - 1) := by simp (config := {decide := true}) [hR1]
  rw [hR1M]
  set R2 := Function.update (Function.update (Function.update (Function.update R1 rD
    (toBits (W - mrS m) (mrD m))) rZ [true]) rCNT []) rS (toBits W (m - 1)) with hR2
  have hloop2 := run_loopR rCNT (prim (.tail (reg rS))) sStep (fun _ => True)
    (fun r _ => run_sStep r) sStep_cnt (fun _ _ _ => trivial) (fun _ _ => trivial)
    (toBits (W - mrS m) (mrD m)) R2 trivial
  rw [hloop2, sStep_iter, length_toBits]
  simp (config := {decide := true}) only [hR2, Function.update_self, Function.update_idem]
  set R3 := Function.update (Function.update (Function.update (Function.update (Function.update
    R1 rD (toBits (W - mrS m) (mrD m))) rZ [true]) rCNT []) rS
    ((toBits W (m - 1)).drop (W - mrS m))) rCNT [] with hR3
  have hS : (R3 rS).length = mrS m := by
    simp (config := {decide := true}) [hR3]; omega
  have hDv : val (R3 rD) = mrD m := by
    simp (config := {decide := true}) [hR3, hR1, hvd]
  have hMv : R3 rM = r rM := by simp (config := {decide := true}) [hR3, hR1]
  have hvm1 : val (toBits W (m - 1)) = m - 1 := by
    rw [val_toBits, Nat.mod_eq_of_lt (by omega)]
  have hI3 : BaseInv R3 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [hR3, hR1, bQ, bY, bAR, bX, bL, bCNT2, bA, bFB, h.t1, h.f1,
        h.oneL, h.oneV, hM0, hvm1] <;>
      first | exact h.mV | omega
  rw [← Function.update_eq_self rKB R3]
  have hloop3 := run_loopR rKB baseBody baseStep BaseInv run_baseBody baseStep_kb
    (fun r w h => baseInv_kb h w) (fun r h => baseInv_step h) (R3 rKB) R3 hI3
  rw [hloop3]
  have hKB : (R3 rKB).length = bl.length := by
    simp (config := {decide := true}) [hR3, hR1, h.kb]
  rw [hKB, baseStep_list n bl R3 [] true hI3
    (by simp (config := {decide := true}) [hR3, hR1, h.t2]) h.lt
    (by simp (config := {decide := true}) [hR3, hR1, h.bas])
    (by simp (config := {decide := true}) [hR3, hR1, h.res])]
  refine ⟨_, rfl, ?_⟩
  simp (config := {decide := true}) only [Function.update_of_ne, Function.update_self, ne_eq,
    not_false_eq_true, Bool.true_and, hS, hDv, hMv, hm]

/-! ### The test -/

/-- **The test** on `m` (in `M`): for even `m`, `RES := [m = 2]`; for `m = 1`, `RES := [false]`;
for odd `m ≥ 3`, the Miller–Rabin block. -/
def main : Prog NT :=
  ifBit (reg rM)
    (eqInto rE rM rONE ⨾ ifBit (reg rE) (cp (reg rRES) (reg rF1)) mr ⨾ clr (reg rE))
    (eqInto rE rM rTWO ⨾ cp (reg rRES) (reg rE) ⨾ clr (reg rE))

/-- What the test answers. -/
def mainB (m : ℕ) (bl : List ℕ) : Bool :=
  if m % 2 = 1 then (if m = 1 then false else bl.all fun a => okB m a (mrD m) (mrS m))
  else decide (m = 2)

theorem hd_eq_parity : ∀ (w : List Bool), w ≠ [] → hd w = decide (val w % 2 = 1)
  | [], h => absurd rfl h
  | b :: w, _ => by cases b <;> simp [val_cons, Nat.add_mod]

theorem uLt_QMO_inj : Function.Injective (uLt rQ rM rONE) := by decide
theorem uLt_QOM_inj : Function.Injective (uLt rQ rONE rM) := by decide
theorem uLt_QMT_inj : Function.Injective (uLt rQ rM rTWO) := by decide
theorem uLt_QTM_inj : Function.Injective (uLt rQ rTWO rM) := by decide

/-- **The test computes `mainB`.** -/
theorem run_main (n : ℕ) (bl : List ℕ) (r : Regs) (h : Pre n bl r) :
    ∃ r', run main (G r) = G r' ∧ r' rRES = [mainB (val (r rM)) bl] := by
  have hb := h.blank
  simp only [scratchRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hb
  have hQ := hb.2.2.2.2.2.2.2.2.2.2.2.1
  have hM0 : r rM ≠ [] := fun h0 => by
    have := h.twoL; rw [h0, List.length_nil] at this
    have h2 := h.twoV; rw [List.eq_nil_of_length_eq_zero this] at h2; simp at h2
  simp only [main, run_ifBitR, hd_eq_parity _ hM0, decide_eq_true_eq]
  by_cases hodd : val (r rM) % 2 = 1
  · rw [if_pos hodd]
    simp only [run_seq]
    rw [run_eqInto rE rM rONE uLt_QMO_inj uLt_QOM_inj (by decide) (by decide) (by decide)
      (by decide) (by decide) r hQ h.t1 h.f1 h.oneL.symm hM0, run_ifBitR]
    simp only [Function.update_self, hd_cons, h.oneV, decide_eq_true_eq]
    by_cases h1 : val (r rM) = 1
    · rw [if_pos h1, run_cpR, run_clrR]
      refine ⟨_, rfl, ?_⟩
      simp (config := {decide := true}) [mainB, hodd, h1, h.f1]
    · rw [if_neg h1]
      have hPre : Pre n bl (Function.update r rE [decide (val (r rM) = 1)]) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          try simp (config := {decide := true}) only [Function.update_of_ne, ne_eq,
            not_false_eq_true]
        all_goals first
          | exact h.res | exact h.oneL | exact h.oneV | exact h.twoL | exact h.twoV | exact h.t1
          | exact h.f1 | exact h.mV | exact h.bas | exact h.kb | exact h.t2 | exact h.lt
          | skip
        intro j hj
        have hjE : j ≠ rE := by
          simp only [scratchRegs, List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
        rw [Function.update_of_ne hjE]; exact h.blank j hj
      have h3 : 3 ≤ val (r rM) := by
        rcases Nat.lt_or_ge (val (r rM)) 3 with hlt | hge
        · interval_cases hv : val (r rM) <;> simp_all
        · exact hge
      obtain ⟨r', hr', hres⟩ := run_mr n bl _ hPre
        (by simp (config := {decide := true}) [hodd]) (by simp (config := {decide := true}) [h3])
      rw [hr', run_clrR]
      refine ⟨_, rfl, ?_⟩
      simp (config := {decide := true}) only [Function.update_of_ne, ne_eq, not_false_eq_true]
        at hres ⊢
      rw [hres]
      simp [mainB, hodd, h1]
  · rw [if_neg hodd]
    simp only [run_seq]
    rw [run_eqInto rE rM rTWO uLt_QMT_inj uLt_QTM_inj (by decide) (by decide) (by decide)
      (by decide) (by decide) r hQ h.t1 h.f1 h.twoL.symm hM0, run_cpR, run_clrR]
    refine ⟨_, rfl, ?_⟩
    simp (config := {decide := true}) [mainB, hodd, h.twoV]

/-! ### The answer is primality -/

theorem okB_iff (m a : ℕ) :
    okB m a (mrD m) (mrS m) = true ↔ a % m = 0 ∨ MRLiar m a := by
  have e1 : (a % m) ^ mrD m % m = a ^ mrD m % m := (Nat.pow_mod _ _ _).symm
  have e2 : ∀ i, (a ^ mrD m % m) ^ 2 ^ i % m = a ^ (2 ^ i * mrD m) % m := fun i => by
    rw [← Nat.pow_mod, ← pow_mul, mul_comm]
  simp only [okB, liarB, e1, e2, MRLiar, Bool.or_eq_true, decide_eq_true_eq]

theorem mainB_prime (ℓ m : ℕ) (B : Finset ℕ) (hB : MRBasesNZ ℓ B) (hm : m < 2 ^ ℓ) :
    mainB m B.toList = decide m.Prime := by
  unfold mainB
  by_cases hodd : m % 2 = 1
  · rw [if_pos hodd]
    by_cases h1 : m = 1
    · subst h1; simp [Nat.not_prime_one]
    · rw [if_neg h1]
      have h3 : 3 ≤ m := by omega
      by_cases hp : m.Prime
      · rw [decide_eq_true hp, List.all_eq_true]
        intro a _
        rw [okB_iff]
        by_cases ha : a % m = 0
        · exact Or.inl ha
        · exact Or.inr (mrLiar_of_prime hp hodd (fun hd => ha (Nat.mod_eq_zero_of_dvd hd)))
      · rw [decide_eq_false hp, Bool.eq_false_iff]
        intro hall
        obtain ⟨a, haB, ha0, hl⟩ := hB m hm (by omega) hodd hp
        rw [List.all_eq_true] at hall
        have := (okB_iff m a).mp (hall a (Finset.mem_toList.mpr haB))
        rcases this with h | h
        · exact ha0 h
        · exact hl h
  · rw [if_neg hodd]
    congr 1
    apply propext
    constructor
    · rintro rfl; exact Nat.prime_two
    · intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h | h
      · omega
      · exact h.symm

/-! ### The prefix: constants and hard-wired bases -/

open Foundations.NumberKit

/-- Write the constants and the bases: `M := m · 0 0` (`ℓ + 2` bits), `ONE`, `TWO`, `[true]`,
`[false]`, `RES := [true]`, the bases (`2ℓ` bits each), their counter, and a `2ℓ`-bit template. -/
def pre (ℓ : ℕ) (bl : List ℕ) : Prog NT :=
  cp (reg rM) (reg rIN) ⨾ prim (.snoc (reg rM) false) ⨾ prim (.snoc (reg rM) false) ⨾
    emitW (reg rONE) (toBits (ℓ + 2) 1) ⨾ emitW (reg rTWO) (toBits (ℓ + 2) 2) ⨾
    emitW (reg rT1) [true] ⨾ emitW (reg rF1) [false] ⨾ emitW (reg rRES) [true] ⨾
    emitW (reg rBAS) (basesWord (2 * ℓ) bl) ⨾ emitW (reg rKB) (List.replicate bl.length false) ⨾
    emitW (reg rT2) (List.replicate (2 * ℓ) false)

/-- **The primality program** for `ℓ`-bit inputs with the hard-wired bases `bl`. -/
def primeProg (ℓ : ℕ) (bl : List ℕ) : Prog NT := pre ℓ bl ⨾ main

theorem run_emitR (j : Fin NR) (C : List Bool) (r : Regs) :
    run (emitW (reg j) C) (G r) = G (Function.update r j (r j ++ C)) := by
  rw [run_emitW, G_reg, update_G]

theorem run_snocR (j : Fin NR) (b : Bool) (r : Regs) :
    run (prim (.snoc (reg j) b)) (G r) = G (Function.update r j (r j ++ [b])) := by
  rw [run_prim]; simp only [Prim.apply, G_reg, update_G]

theorem val_append_false (w : List Bool) : val (w ++ [false]) = val w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [val_cons, ih]

theorem G_blank : G (fun _ => []) = fun _ => [] := by
  funext i; simp [G]

theorem inputStore_eq (x : List Bool) :
    inputStore (reg rIN) x = G (Function.update (fun _ => []) rIN x) := by
  rw [← update_G, G_blank]; rfl

theorem length_basesWord (n : ℕ) (bl : List ℕ) : (basesWord n bl).length = n * bl.length := by
  induction bl with
  | nil => simp [basesWord]
  | cons a bl ih =>
    simp only [basesWord, List.map_cons, List.flatten_cons, List.length_append, length_toBits]
      at ih ⊢
    rw [ih, List.length_cons]; ring

/-- **The program decides primality.** -/
theorem run_primeProg (ℓ m : ℕ) (B : Finset ℕ) (hB : MRBasesNZ ℓ B)
    (hBl : ∀ a ∈ B, a < 2 ^ (2 * ℓ)) (hm : m < 2 ^ ℓ) :
    run (primeProg ℓ B.toList) (inputStore (reg rIN) (toBits ℓ m)) (reg rRES) =
      [decide m.Prime] := by
  rw [inputStore_eq]
  simp only [primeProg, pre, run_seq]
  rw [run_cpR, run_snocR, run_snocR, run_emitR, run_emitR, run_emitR, run_emitR, run_emitR,
    run_emitR, run_emitR, run_emitR]
  have key : ∀ r1 : Regs, Pre (2 * ℓ) B.toList r1 → val (r1 rM) = m →
      run main (G r1) (reg rRES) = [decide m.Prime] := fun r1 hP hv => by
    obtain ⟨r', hr', hres⟩ := run_main (2 * ℓ) B.toList r1 hP
    rw [hr', G_reg, hres, hv, mainB_prime ℓ m B hB hm]
  have hm2 : 2 * m ≤ 2 ^ (ℓ + 2) := by
    have : 2 ^ (ℓ + 2) = 4 * 2 ^ ℓ := by ring
    omega
  have hval : ∀ v, v < 2 ^ (ℓ + 2) → val (toBits (ℓ + 2) v) = v := fun v hv => by
    rw [val_toBits, Nat.mod_eq_of_lt hv]
  have h2l : 4 ≤ 2 ^ (ℓ + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (ℓ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hvM : val (toBits ℓ m ++ [false] ++ [false]) = m := by
    rw [val_append_false, val_append_false, val_toBits, Nat.mod_eq_of_lt hm]
  apply key
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp (config := {decide := true}) only [Function.update_self,
      Function.update_of_ne, ne_eq, not_false_eq_true, List.nil_append, List.length_append,
      length_toBits, List.length_cons, List.length_nil, List.length_replicate]
    · rw [hval 1 (by omega)]
    · rw [hval 2 (by omega)]
    · rw [hvM]; simpa using hm2
    · intro a ha; exact hBl a (Finset.mem_toList.mp ha)
    · intro j hj
      simp only [scratchRegs, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
        simp (config := {decide := true})
  · simp (config := {decide := true}) only [Function.update_of_ne, ne_eq,
      not_false_eq_true, Function.update_self, List.nil_append]
    exact hvM

/-! ### Bounds -/

theorem loopFree_emitW {k : ℕ} (o : Fin k) : ∀ C, (emitW o C).LoopFree
  | [] => trivial
  | _ :: bs => ⟨trivial, loopFree_emitW o bs⟩

theorem pcount_emitW {k : ℕ} (o : Fin k) : ∀ C, (emitW o C).pcount = C.length + 1
  | [] => rfl
  | _ :: bs => by
    simp only [emitW, Prog.pcount, pcount_emitW o bs, List.length_cons]; ring

theorem size_le_pcount {k : ℕ} : ∀ p : Prog k, p.LoopFree → p.size ≤ 60 * p.pcount
  | .prim q, _ => by cases q <;> simp [Prog.size, Prog.pcount, Prim.pad]
  | .coin _, _ => by simp [Prog.size, Prog.pcount]
  | .seq p q, h => by
    have := size_le_pcount p h.1; have := size_le_pcount q h.2
    simp only [Prog.size, Prog.pcount]; omega
  | .ifBlank _ p q, h => by
    have := size_le_pcount p h.1; have := size_le_pcount q h.2
    simp only [Prog.size, Prog.pcount]; omega
  | .ifBit _ p q, h => by
    have := size_le_pcount p h.1; have := size_le_pcount q h.2
    simp only [Prog.size, Prog.pcount]; omega
  | .loop _ _, h => h.elim

theorem loopFree_pre (ℓ : ℕ) (bl : List ℕ) : (pre ℓ bl).LoopFree := by
  simp only [pre, Prog.LoopFree, loopFree_emitW, and_self, true_and]

theorem pcount_pre (ℓ : ℕ) (bl : List ℕ) :
    (pre ℓ bl).pcount = 3 + (ℓ + 3) + (ℓ + 3) + 2 + 2 + 2 + (2 * ℓ * bl.length + 1) +
      (bl.length + 1) + (2 * ℓ + 1) := by
  simp only [pre, Prog.pcount, pcount_emitW, length_toBits, length_basesWord,
    List.length_replicate, List.length_cons, List.length_nil]
  ring

theorem noGrow_main : main.NoGrow := rfl
theorem coinFree_main : main.CoinFree := rfl
theorem wf_main : main.WF := wf_of_wfB (by decide)
theorem tbD_main : Prog.tbD main = 5 := rfl

theorem coinFree_seq {k : ℕ} {p q : Prog k} (hp : p.CoinFree) (hq : q.CoinFree) :
    (p ⨾ q).CoinFree := by
  simp only [Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *; exact ⟨hp, hq⟩

theorem coinFree_primeProg (ℓ : ℕ) (bl : List ℕ) : (primeProg ℓ bl).CoinFree := by
  refine coinFree_seq ?_ coinFree_main
  simp only [pre]
  refine coinFree_seq rfl (coinFree_seq rfl (coinFree_seq rfl ?_))
  repeat' (first | exact coinFree_emitW _ _ | refine coinFree_seq (coinFree_emitW _ _) ?_)

theorem wf_primeProg (ℓ : ℕ) (bl : List ℕ) : (primeProg ℓ bl).WF := by
  refine ⟨?_, wf_main⟩
  simp only [pre]
  refine ⟨trivial, trivial, trivial, ?_⟩
  repeat' (first | exact wf_emitW _ _ | refine ⟨wf_emitW _ _, ?_⟩)

/-- **The bounds of the primality program**: with `X = (ℓ + 1)²` and at most `3ℓ` bases,
`timeBound + lenBound + size ≤ C X^5`. -/
theorem bounds_primeProg (ℓ : ℕ) (bl : List ℕ) (hbl : bl.length ≤ 3 * ℓ) :
    Prog.timeBound (primeProg ℓ bl) ℓ + Prog.lenBound (primeProg ℓ bl) ℓ + (primeProg ℓ bl).size ≤
      (3841 + Prog.tbC main * 32 ^ 5 + main.size) * (ℓ + 1) ^ 10 := by
  set X := (ℓ + 1) ^ 2 with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hlX : ℓ ≤ X := by rw [hX]; nlinarith
  have hX5 : (ℓ + 1) ^ 10 = X ^ 5 := by rw [hX, ← pow_mul]
  have hXX : X ≤ X ^ 5 := Nat.le_self_pow (by norm_num) _
  have hX2 : X * X ≤ X ^ 5 := by
    calc X * X = X ^ 2 := (pow_two X).symm
      _ ≤ X ^ 5 := Nat.pow_le_pow_right hX1 (by norm_num)
  set pc := (pre ℓ bl).pcount with hpc
  have hpc30 : pc ≤ 30 * X := by
    rw [hpc, pcount_pre, hX]
    have : 2 * ℓ * bl.length ≤ 6 * ℓ * ℓ := by nlinarith
    nlinarith
  have t1 := Prog.timeBound_le_pcount _ (loopFree_pre ℓ bl) ℓ
  have l1 := Prog.lenBound_le_pcount _ (loopFree_pre ℓ bl) ℓ
  have s1 := size_le_pcount _ (loopFree_pre ℓ bl)
  set L1 := Prog.lenBound (pre ℓ bl) ℓ with hL1
  have t2 := Prog.timeBound_le main noGrow_main L1
  have l2 := Prog.lenBound_eq main noGrow_main L1
  have eT : Prog.timeBound (primeProg ℓ bl) ℓ =
      Prog.timeBound (pre ℓ bl) ℓ + Prog.timeBound main L1 := rfl
  have eL : Prog.lenBound (primeProg ℓ bl) ℓ = Prog.lenBound main L1 := rfl
  have eS : (primeProg ℓ bl).size = (pre ℓ bl).size + main.size := rfl
  rw [eT, eL, eS, l2, hX5]
  rw [tbD_main] at t2
  -- the prefix
  have a1 : pc * (2 * (ℓ + pc) + 5) ≤ 2010 * X ^ 5 := by
    have : pc * (2 * (ℓ + pc) + 5) ≤ 30 * X * (67 * X) :=
      Nat.mul_le_mul hpc30 (by omega)
    nlinarith
  -- the test
  have a2 : (L1 + 1) ^ 5 ≤ 32 ^ 5 * X ^ 5 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 5
  have a3 : Prog.tbC main * (L1 + 1) ^ 5 ≤ Prog.tbC main * 32 ^ 5 * X ^ 5 := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ a2
  have a4 : L1 ≤ 31 * X ^ 5 := by omega
  have a5 : (pre ℓ bl).size ≤ 1800 * X ^ 5 := by omega
  have a6 : main.size ≤ main.size * X ^ 5 := Nat.le_mul_of_pos_right _ (by positivity)
  have : (3841 + Prog.tbC main * 32 ^ 5 + main.size) * X ^ 5 =
      2010 * X ^ 5 + Prog.tbC main * 32 ^ 5 * X ^ 5 + 31 * X ^ 5 + 1800 * X ^ 5 +
        main.size * X ^ 5 := by ring
  rw [this]
  linarith

/-! ### `PrimalityProg` -/

/-- **An exact primality program from hard-wired bases**: `MRBasesNZExist → PrimalityProg`, with
`47` tapes and `timeBound + lenBound + size ≤ (3841 + 32^5 tbC + size main) (ℓ + 1)^10`. -/
theorem primalityProg_of_basesNZ (h : MRBasesNZExist) : PrimalityProg := by
  refine ⟨3841 + Prog.tbC main * 32 ^ 5 + main.size, 10, fun ℓ => ?_⟩
  obtain ⟨B, hcard, hlt, hB⟩ := h ℓ
  refine ⟨NT, primeProg ℓ B.toList, reg rIN, reg rRES, by show 47 ≤ _; omega, wf_primeProg _ _,
    coinFree_primeProg _ _, fun m hm => run_primeProg ℓ m B hB hlt hm,
    bounds_primeProg ℓ B.toList (by rw [Finset.length_toList]; exact hcard)⟩

end Foundations.RSATDF.MRProg
